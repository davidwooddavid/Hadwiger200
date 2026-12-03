import HadwigerConstant.Arithmetic.Assembly
import Mathlib

/-!
# Exact parameter estimates for the reserved prefix

These are the probability-parameter, tail-exponent and union-bound
calculations in paper Lemma `ext2:prefix` (7.4). Every estimate holds
throughout the stated range, including h at the threshold exp740.
-/

set_option autoImplicit false

namespace HadwigerConstant.Extraction

open HadwigerConstant.Arithmetic.Assembly

/-- The coefficients in7.4 have the exact ranges used by both palettes. -/
theorem reserve_coefficient_bounds {σ : ℝ} (hσ : 9 ≤ σ) :
    1 / 2 < prefixA σ ∧ prefixA σ ≤ 9 / 16 ∧
      2 * prefixA σ = σ / (σ - 1) := by
  have hd : 0 < σ - 1 := by linarith
  have hd2 : 0 < 2 * (σ - 1) := by positivity
  refine ⟨?_, ?_, ?_⟩
  · unfold prefixA
    apply (lt_div_iff₀ hd2).mpr
    linarith
  · unfold prefixA
    apply (div_le_iff₀ hd2).mpr
    linarith
  · unfold prefixA
    field_simp

/-- The actual reservation probability and means in7.4, before choosing
omega=h^(9/10). The proof only uses0<omega<=h at this stage. -/
theorem reservation_parameter_bounds {σ h k j U ω : ℝ}
    (hσ : 9 ≤ σ) (hh : 0 < h) (hk : 3 * h / 2 ≤ k) (hk8 : k ≤ 8 * h)
    (hj0 : 0 ≤ j) (hj : j ≤ 2 * k) (hU : σ * k ≤ U)
    (hω : 0 < ω) (hωh : ω ≤ h) :
    let q := (j + h) / 2
    let p := (q + ω) / (U - k)
    0 < p ∧ p < 1 ∧ p * (U - k) = q + ω ∧
      p * U ≤ 2 * prefixA σ * (q + ω) ∧ q + ω ≤ 19 * h / 2 ∧
      p * U ≤ 171 * h / 16 ∧ 2 * (q + ω) ≤ 24 * h ∧
      2 * (p * U + ω / 3) ≤ 24 * h := by
  let q := (j + h) / 2
  let p := (q + ω) / (U - k)
  change 0 < p ∧ p < 1 ∧ p * (U - k) = q + ω ∧
    p * U ≤ 2 * prefixA σ * (q + ω) ∧ q + ω ≤ 19 * h / 2 ∧
    p * U ≤ 171 * h / 16 ∧ 2 * (q + ω) ≤ 24 * h ∧
    2 * (p * U + ω / 3) ≤ 24 * h
  have hkpos : 0 < k := by linarith
  have hU9 : 9 * k ≤ U := by
    exact (mul_le_mul_of_nonneg_right hσ hkpos.le).trans hU
  have hden : 0 < U - k := by linarith
  have hq : 0 < q := by dsimp [q]; linarith
  have hsmall : q + ω ≤ 2 * k := by dsimp [q]; linarith
  have hmean : q + ω ≤ 19 * h / 2 := by dsimp [q]; linarith
  have hp0 : 0 < p := div_pos (by linarith) hden
  have hp1 : p < 1 := by
    dsimp [p]
    apply (div_lt_one hden).mpr
    linarith
  have hretained : p * (U - k) = q + ω := by dsimp [p]; field_simp
  have hcoeff := reserve_coefficient_bounds hσ
  have hratio : U / (U - k) ≤ σ / (σ - 1) := by
    apply (div_le_div_iff₀ hden (by linarith : 0 < σ - 1)).mpr
    nlinarith
  have houtside : p * U ≤ 2 * prefixA σ * (q + ω) := by
    calc
      p * U = U / (U - k) * (q + ω) := by dsimp [p]; ring
      _ ≤ σ / (σ - 1) * (q + ω) :=
        mul_le_mul_of_nonneg_right hratio (by linarith)
      _ = _ := by rw [hcoeff.2.2]
  have houtside' : p * U ≤ 171 * h / 16 := by
    have hc : 2 * prefixA σ ≤ 9 / 8 := by linarith [hcoeff.2.1]
    have hbound : 2 * prefixA σ * (q + ω) ≤ (9 / 8) * (19 * h / 2) :=
      mul_le_mul hc hmean (by linarith) (by norm_num)
    linarith
  exact ⟨hp0, hp1, hretained, houtside, hmean, houtside', by linarith, by linarith⟩

/-- The paper's common tail bound follows whenever the denominator is
at most24h and omega squared equals h times the chosen rate. -/
theorem reservation_exponent_bound {h ω η d : ℝ} (hη : 0 ≤ η)
    (hd : 0 < d) (hden : d ≤ 24 * h) (hsq : ω ^ 2 = h * η) :
    Real.exp (-ω ^ 2 / d) ≤ Real.exp (-η / 24) := by
  apply Real.exp_le_exp.mpr
  have hmul := mul_le_mul_of_nonneg_left hden hη
  have hfrac : η / 24 ≤ ω ^ 2 / d := by
    apply (le_div_iff₀ hd).mpr
    nlinarith
  simpa only [neg_div] using (neg_le_neg hfrac)

/-- A short exact Taylor certificate used in the7.4 union bound. -/
theorem exp_six_gt_144 : (144 : ℝ) < Real.exp 6 := by
  have hs := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 3) 4
  norm_num [Finset.sum_range_succ, Nat.factorial] at hs
  rw [show (6 : ℝ) = 3 + 3 by norm_num, Real.exp_add]
  nlinarith [Real.exp_pos 3]

/-- The total failure budget is strictly below one throughout y>=740.
Here h=exp(y) and eta=exp(4y/5), exactly the paper's normalization. -/
theorem reservation_failure_budget {y : ℝ} (hy : 740 ≤ y) :
    144 * (Real.exp y) ^ 2 * Real.exp (-Real.exp (4 * y / 5) / 24) < 1 := by
  have hsmall : (24 : ℝ) ≤ Real.exp (y / 10) := by
    have h := Real.add_one_le_exp (y / 10)
    linarith
  have hsplit : Real.exp (4 * y / 5) = Real.exp (7 * y / 10) * Real.exp (y / 10) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have hrate : Real.exp (7 * y / 10) ≤ Real.exp (4 * y / 5) / 24 := by
    rw [hsplit]
    apply (le_div_iff₀ (by norm_num : (0 : ℝ) < 24)).mpr
    exact mul_le_mul_of_nonneg_left hsmall (Real.exp_pos _).le
  have hpow := Real.pow_div_factorial_le_exp (7 * y / 10) (by linarith : 0 ≤ 7 * y / 10) 2
  norm_num [Nat.factorial] at hpow
  have hyy := mul_nonneg (sub_nonneg.mpr hy) (show 0 ≤ y by linarith)
  have hlinear : 6 + 2 * y < Real.exp (7 * y / 10) := by nlinarith
  have hnegative : 6 + 2 * y - Real.exp (4 * y / 5) / 24 < 0 := by linarith
  calc
    _ = 144 * Real.exp (2 * y) * Real.exp (-Real.exp (4 * y / 5) / 24) := by
      rw [show Real.exp (2 * y) = (Real.exp y) ^ 2 by simpa using Real.exp_nat_mul y 2]
    _ < Real.exp 6 * Real.exp (2 * y) * Real.exp (-Real.exp (4 * y / 5) / 24) := by
      gcongr
      exact exp_six_gt_144
    _ = Real.exp (6 + 2 * y - Real.exp (4 * y / 5) / 24) := by
      rw [← Real.exp_add, ← Real.exp_add]
      congr 1
      ring
    _ < 1 := Real.exp_lt_one_iff.mpr hnegative

/-- The squared-deviation identity and bounds for the paper's omega. -/
theorem reservation_power_bounds {h : ℝ} (hlarge : Real.exp 740 ≤ h) :
    0 < h ^ (9 / 10 : ℝ) ∧ h ^ (9 / 10 : ℝ) ≤ h ∧
      (h ^ (9 / 10 : ℝ)) ^ 2 = h * h ^ (4 / 5 : ℝ) ∧
      144 * h ^ 2 * Real.exp (-h ^ (4 / 5 : ℝ) / 24) < 1 := by
  have hh : 0 < h := (Real.exp_pos _).trans_le hlarge
  have hlog : 740 ≤ Real.log h := by
    have hl := Real.log_le_log (Real.exp_pos 740) hlarge
    simpa only [Real.log_exp] using hl
  have hω : h ^ (9 / 10 : ℝ) = Real.exp (9 * Real.log h / 10) := by
    rw [Real.rpow_def_of_pos hh]
    congr 1
    ring
  have hη : h ^ (4 / 5 : ℝ) = Real.exp (4 * Real.log h / 5) := by
    rw [Real.rpow_def_of_pos hh]
    congr 1
    ring
  refine ⟨Real.rpow_pos_of_pos hh _, ?_, ?_, ?_⟩
  · rw [hω]
    calc
      _ ≤ Real.exp (Real.log h) := Real.exp_le_exp.mpr (by linarith)
      _ = h := Real.exp_log hh
  · rw [hω, hη]
    calc
      _ = Real.exp (2 * (9 * Real.log h / 10)) := (Real.exp_nat_mul _ 2).symm
      _ = Real.exp (Real.log h + 4 * Real.log h / 5) := congrArg Real.exp (by ring)
      _ = Real.exp (Real.log h) * Real.exp (4 * Real.log h / 5) := Real.exp_add _ _
      _ = _ := by rw [Real.exp_log hh]
  · have hb := reservation_failure_budget hlog
    rw [Real.exp_log hh] at hb
    simpa only [hη] using hb

end HadwigerConstant.Extraction
