import HadwigerConstant.Arithmetic.DistrictParameters
import Mathlib.Algebra.Order.Floor.Semiring

/-! # Exact integer rounding and large-order domains for districts and junctions -/

set_option autoImplicit false
namespace HadwigerConstant.Districts
open scoped Classical

lemma large_t_domain {t : ℕ} (hlarge : Real.exp 740 ≤ (t : ℝ)) :
    1000 ≤ t ∧ 740 ≤ Real.log (t : ℝ) := by
  have he2 := Real.pow_div_factorial_le_exp (740 : ℝ) (by norm_num) 2
  norm_num [Nat.factorial] at he2
  have ht : (1000 : ℝ) ≤ t := by linarith
  refine ⟨by exact_mod_cast ht, ?_⟩
  simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos 740) hlarge

lemma district_connectivity_rounding (t : ℕ) (ht : 3 ≤ t) :
    let k := ⌈(201 / 100 : ℝ) * t⌉₊ - 1
    1 ≤ k ∧ (k : ℝ) < (201 / 100 : ℝ) * t ∧
      k + 1 = ⌈(201 / 100 : ℝ) * t⌉₊ := by
  let c := ⌈(201 / 100 : ℝ) * t⌉₊
  have hc : (201 / 100 : ℝ) * t ≤ (c : ℝ) := Nat.le_ceil _
  have hcupper : (c : ℝ) < (201 / 100 : ℝ) * t + 1 := Nat.ceil_lt_add_one (by positivity)
  have htR : (3 : ℝ) ≤ t := by exact_mod_cast ht
  have hcn : 2 ≤ c := by
    by_contra h
    have hcr : (c : ℝ) ≤ 1 := by exact_mod_cast (show c ≤ 1 by omega)
    linarith
  have hcast : ((c - 1 : ℕ) : ℝ) = (c : ℝ) - 1 := by rw [Nat.cast_sub (by omega), Nat.cast_one]
  change 1 ≤ c - 1 ∧ ((c - 1 : ℕ) : ℝ) < _ ∧ c - 1 + 1 = c
  rw [hcast]
  exact ⟨by omega, by linarith, by omega⟩

end HadwigerConstant.Districts
