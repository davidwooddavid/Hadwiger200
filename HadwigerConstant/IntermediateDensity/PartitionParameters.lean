import HadwigerConstant.Arithmetic.IntermediateDensityTails
import Mathlib.Algebra.Order.Floor.Semifield

/-!
# The literal four-fifths partition size

The large random side has size ceil(4n/5). Its complementary size is
exactly floor(n/5), including all integer remainders. These identities
connect the actual subset law to both partition tail estimates.
-/

set_option autoImplicit false
namespace HadwigerConstant.IntermediateDensity
open Arithmetic.IntermediateDensity

noncomputable def partitionSize (n : ℕ) : ℕ := ⌈(4 / 5 : ℝ) * n⌉₊

theorem partitionSize_eq (n : ℕ) : partitionSize n = n - n / 5 := by
  by_cases hn : n = 0
  · subst n
    norm_num [partitionSize]
  have hn0 : 0 < n := by omega
  have hdiv : n / 5 < n := Nat.div_lt_self hn0 (by norm_num)
  have hle : n / 5 ≤ n := by omega
  have hm : 1 ≤ n - n / 5 := by omega
  have hfloor0 : 0 ≤ (n : ℝ) / 5 := by positivity
  have hfloor : ⌊(n : ℝ) / 5⌋₊ = n / 5 := by
    simpa only [Nat.cast_ofNat] using (Nat.floor_div_eq_div (K := ℝ) n 5)
  have hlo : ((n / 5 : ℕ) : ℝ) ≤ (n : ℝ) / 5 := by
    simpa only [hfloor] using Nat.floor_le hfloor0
  have hhi : (n : ℝ) / 5 < ((n / 5 : ℕ) : ℝ) + 1 := by
    simpa only [hfloor] using Nat.lt_floor_add_one ((n : ℝ) / 5)
  apply (Nat.ceil_eq_iff (by omega : n - n / 5 ≠ 0)).mpr
  constructor
  · rw [Nat.cast_sub hm, Nat.cast_one, Nat.cast_sub hle]
    linarith
  · rw [Nat.cast_sub hle]
    linarith

theorem partitionSize_bounds (n : ℕ) (hn : 10 ≤ n) :
    2 ≤ partitionSize n ∧ partitionSize n < n ∧
      n - partitionSize n = n / 5 ∧
      (4 / 5 : ℝ) * n ≤ partitionSize n ∧
      (partitionSize n : ℝ) < (4 / 5 : ℝ) * n + 1 := by
  have hNlower := Nat.le_ceil ((4 / 5 : ℝ) * n)
  have hNupper := Nat.ceil_lt_add_one (show 0 ≤ (4 / 5 : ℝ) * n by positivity)
  have hdiv := Nat.div_le_self n 5
  have hdivPos : 1 ≤ n / 5 := by omega
  have hN2 : 2 ≤ partitionSize n := by
    have hnR : (10 : ℝ) ≤ n := by exact_mod_cast hn
    have hreal : (2 : ℝ) ≤ partitionSize n := by
      dsimp [partitionSize]
      linarith
    exact_mod_cast hreal
  refine ⟨hN2, ?_, ?_, hNlower, hNupper⟩
  · rw [partitionSize_eq]
    omega
  · rw [partitionSize_eq]
    omega

end HadwigerConstant.IntermediateDensity
