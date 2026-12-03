import HadwigerConstant.Extraction.ReserveParameters
import Mathlib.Analysis.SumIntegralComparisons

/-!
# The exact prefix-loss function and its average

These are C_sigma and its stated average in Lemmas7.4--7.7. The integral
identity and the discrete-prefix budget are proved in separate modules,
using the same functions and the coefficients already fixed by the paper.
-/

set_option autoImplicit false
namespace HadwigerConstant.Extraction

open Arithmetic.Assembly

/-- The paper's smaller of the greedy and reserved-palette loss bounds. -/
noncomputable def prefixCost (σ h z : ℝ) : ℝ := min z (prefixA σ * (z + h))

/-- The exact stated average of C_sigma on [0,k] in7.5. -/
noncomputable def prefixAverage (σ h k : ℝ) : ℝ :=
  prefixA σ / 2 * k + prefixA σ * h - prefixD σ * h ^ 2 / k

lemma prefixCost_continuous (σ h : ℝ) : Continuous (prefixCost σ h) := by
  exact continuous_id.min (continuous_const.mul (continuous_id.add continuous_const))

lemma prefixCost_monotone {σ : ℝ} (hσ : 9 ≤ σ) (h : ℝ) : Monotone (prefixCost σ h) := by
  have hA : 0 ≤ prefixA σ := (by norm_num : (0 : ℝ) < 1 / 2).le.trans (reserve_coefficient_bounds hσ).1.le
  intro x y hxy
  exact min_le_min hxy (mul_le_mul_of_nonneg_left (by linarith : x + h ≤ y + h) hA)

lemma prefixCost_zero {σ h : ℝ} (hσ : 9 ≤ σ) (hh : 0 ≤ h) : prefixCost σ h 0 = 0 := by
  have hA : 0 ≤ prefixA σ := (by norm_num : (0 : ℝ) < 1 / 2).le.trans (reserve_coefficient_bounds hσ).1.le
  exact min_eq_left (by simpa using mul_nonneg hA hh)

lemma prefixCost_half_bound {σ h z : ℝ} (hσ : 9 ≤ σ) (hh : 0 ≤ h) (hz : 0 ≤ z) :
    z / 2 ≤ prefixCost σ h z := by
  have hA := (reserve_coefficient_bounds hσ).1.le
  have hmul : z / 2 ≤ prefixA σ * z := by nlinarith
  have hAh : 0 ≤ prefixA σ * h := mul_nonneg (by linarith) hh
  exact le_min (by linarith) (by nlinarith)

lemma prefixCost_nonneg {σ h z : ℝ} (hσ : 9 ≤ σ) (hh : 0 ≤ h) (hz : 0 ≤ z) :
    0 ≤ prefixCost σ h z := (by linarith : (0 : ℝ) ≤ z / 2).trans (prefixCost_half_bound hσ hh hz)

end HadwigerConstant.Extraction
