import HadwigerConstant.Extraction.PrefixCost

/-!
# The exact integral in Lemma7.5

Splitting the minimum of the two affine loss bounds at their actual
crossing point gives the exact average used in the extraction template.
The real parameter ranges are kept explicit throughout this computation.
-/

set_option autoImplicit false
namespace HadwigerConstant.Extraction

open Arithmetic.Assembly
open MeasureTheory intervalIntegral

/-- The two affine bounds cross at A*h/(1-A). -/
lemma cap_integral {A h k : ℝ} (hA0 : 0 < A) (hA1 : A < 1) (hh : 0 ≤ h)
    (hk : 0 < k) (hcross : A * h / (1 - A) ≤ k) :
    (∫ z in (0 : ℝ)..k, min z (A * (z + h))) =
      k * (A / 2 * k + A * h - (A ^ 2 / (2 * (1 - A))) * h ^ 2 / k) := by
  let c := A * h / (1 - A)
  have hden : 0 < 1 - A := by linarith
  have hc0 : 0 ≤ c := div_nonneg (mul_nonneg hA0.le hh) hden.le
  have hceq : (1 - A) * c = A * h := by dsimp [c]; field_simp
  have hcont : Continuous (fun z : ℝ => min z (A * (z + h))) :=
    continuous_id.min (continuous_const.mul (continuous_id.add continuous_const))
  have hleft : (∫ z in (0 : ℝ)..c, min z (A * (z + h))) = c ^ 2 / 2 := by
    calc
      _ = ∫ z in (0 : ℝ)..c, z := by
        apply intervalIntegral.integral_congr
        intro z hz
        rw [Set.uIcc_of_le hc0] at hz
        apply min_eq_left
        have hzle := hz.2
        nlinarith
      _ = c ^ 2 / 2 := by simp
  have hright : (∫ z in c..k, min z (A * (z + h))) =
      A * ((k ^ 2 - c ^ 2) / 2 + h * (k - c)) := by
    calc
      _ = ∫ z in c..k, A * (z + h) := by
        apply intervalIntegral.integral_congr
        intro z hz
        rw [Set.uIcc_of_le hcross] at hz
        apply min_eq_right
        have hzle := hz.1
        nlinarith
      _ = A * ((k ^ 2 - c ^ 2) / 2 + h * (k - c)) := by
        rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add
          (f := fun z : ℝ => z) (g := fun _ : ℝ => h)
          (continuous_id.intervalIntegrable c k) intervalIntegrable_const]
        simp only [integral_id, intervalIntegral.integral_const, smul_eq_mul]
        ring
  rw [← intervalIntegral.integral_add_adjacent_intervals (hcont.intervalIntegrable 0 c)
    (hcont.intervalIntegrable c k), hleft, hright]
  dsimp [c]
  field_simp
  ring

/-- The exact displayed average formula in7.5, throughout the paper's
parameter range. The hypotheses do not use numerical approximations. -/
theorem prefixCost_integral {σ h k : ℝ} (hσ : 9 ≤ σ) (hh : 0 ≤ h)
    (hk : 0 < k) (hkh : 3 * h / 2 ≤ k) :
    (∫ z in (0 : ℝ)..k, prefixCost σ h z) = k * prefixAverage σ h k := by
  have hb := reserve_coefficient_bounds hσ
  have hA0 : 0 < prefixA σ := by linarith [hb.1]
  have hA1 : prefixA σ < 1 := by linarith [hb.2.1]
  have hcross : prefixA σ * h / (1 - prefixA σ) ≤ k := by
    apply (div_le_iff₀ (by linarith : 0 < 1 - prefixA σ)).mpr
    have hk0 := hk.le
    nlinarith [mul_nonneg (by linarith : 0 ≤ 9 / 16 - prefixA σ) hh]
  exact cap_integral hA0 hA1 hh hk hcross

/-- The displayed average is positive for every positive integration
length in the required parameter range. -/
theorem prefixAverage_pos {σ h k : ℝ} (hσ : 9 ≤ σ) (hh : 0 ≤ h)
    (hk : 0 < k) (hkh : 3 * h / 2 ≤ k) : 0 < prefixAverage σ h k := by
  have hbound : (∫ x in (0 : ℝ)..k, x / 2) ≤
      ∫ x in (0 : ℝ)..k, prefixCost σ h x := by
    apply intervalIntegral.integral_mono_on hk.le
      ((continuous_id.div_const 2).intervalIntegrable _ _)
      ((prefixCost_continuous σ h).intervalIntegrable _ _)
    intro x hx
    exact prefixCost_half_bound hσ hh hx.1
  rw [intervalIntegral.integral_div, integral_id, prefixCost_integral hσ hh hk hkh] at hbound
  norm_num only [zero_pow, sub_zero] at hbound
  nlinarith [sq_pos_of_pos hk]

end HadwigerConstant.Extraction
