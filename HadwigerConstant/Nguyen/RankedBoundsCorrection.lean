import HadwigerConstant.Nguyen.FinalInequality

/-! The positive correction in Nguyen's hard rank estimate. Each bound
is the exact cleared-denominator version of the source's reciprocal step. -/

set_option autoImplicit false
namespace HadwigerConstant.Nguyen

/-- The two reciprocal factors are bounded at T=tau+D, with t+1≥2.
The final hypothesis is precisely checked equation8 after clearing T. -/
theorem hard_correction_bound {k d tau D t x : ℝ}
    (hk : 0 ≤ k) (hD : 0 ≤ D) (htau : D < tau) (ht : 1 ≤ t)
    (hxt : t * (tau + D) ≤ x) (hxk : x ≤ k)
    (heq8 : (k - (tau + D)) * (tau - D) ≤ 2 * d * (tau + D)) :
    (k - x) * ((t + 1) * tau - x) ≤ d * x * (t + 1) := by
  let T := tau + D
  have hT : 0 < T := by dsimp [T]; linarith
  have hxt' : t * T ≤ x := hxt
  have hxT : T ≤ x := by nlinarith [mul_nonneg (sub_nonneg.mpr ht) hT.le]
  have hx0 : 0 ≤ x := hT.le.trans hxT
  have h2A : 2 * ((t + 1) * tau - x) ≤ (t + 1) * (tau - D) := by
    nlinarith [mul_nonneg (sub_nonneg.mpr ht) hT.le]
  have hratio : (k - x) * T ≤ (k - T) * x := by
    nlinarith [mul_nonneg hk (sub_nonneg.mpr hxT)]
  have hfactor1 : 0 ≤ (k - x) * T := mul_nonneg (sub_nonneg.mpr hxk) hT.le
  have hfactor2 : 0 ≤ (t + 1) * (tau - D) := mul_nonneg (by linarith) (by linarith)
  have hfactor3 : 0 ≤ (t + 1) * x := mul_nonneg (by linarith) hx0
  have h1 := mul_le_mul_of_nonneg_right h2A hfactor1
  have h2 := mul_le_mul_of_nonneg_left hratio hfactor2
  have h3 := mul_le_mul_of_nonneg_left heq8 hfactor3
  have hscaled : (2 * T) * ((k - x) * ((t + 1) * tau - x)) ≤
      (2 * T) * (d * x * (t + 1)) := by
    change (k - T) * (tau - D) ≤ 2 * d * T at heq8
    dsimp [T] at h1 h2 h3 ⊢
    nlinarith only [h1, h2, h3]
  exact (mul_le_mul_iff_right₀ (by positivity : 0 < 2 * T)).mp hscaled

end HadwigerConstant.Nguyen
