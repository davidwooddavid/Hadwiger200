import Mathlib

/-! The basic reciprocal rank estimate in Nguyen Claims4.12--4.13,
proved after clearing the two positive denominators. -/

set_option autoImplicit false
namespace HadwigerConstant.Nguyen

/-- The rank/list inequality when x is at least (t+1)tau. -/
theorem basic_rank_bound {k tau t x y i : ℕ}
    (_hk : 1 ≤ k) (htau : 1 ≤ tau) (_hi : 1 ≤ i)
    (htaux : tau ≤ x) (hxk : x < k)
    (hy : (t + 1) * y ≤ t * k + x)
    (hrank : i * x < k * tau) (hlarge : (t + 1) * tau ≤ x) :
    y + i < k + tau := by
  have hxpos : 0 < (x : ℝ) := by exact_mod_cast (show 0 < x by omega)
  have htpos : 0 < (t : ℝ) + 1 := by positivity
  have hxkR : (x : ℝ) < k := by exact_mod_cast hxk
  have hyR : ((t : ℝ) + 1) * y ≤ (t : ℝ) * k + x := by exact_mod_cast hy
  have hrankR : (i : ℝ) * x < (k : ℝ) * tau := by exact_mod_cast hrank
  have hlargeR : ((t : ℝ) + 1) * tau ≤ x := by exact_mod_cast hlarge
  have h1 := mul_le_mul_of_nonneg_right hyR hxpos.le
  have h2 := mul_lt_mul_of_pos_left hrankR htpos
  have h3 := mul_nonneg (sub_nonneg.mpr hxkR.le) (sub_nonneg.mpr hlargeR)
  have hscaled : (x : ℝ) * ((t : ℝ) + 1) * ((y : ℝ) + i) <
      (x : ℝ) * ((t : ℝ) + 1) * ((k : ℝ) + tau) := by nlinarith only [h1, h2, h3]
  have hfinal := (mul_lt_mul_iff_right₀ (mul_pos hxpos htpos)).mp hscaled
  exact_mod_cast hfinal

end HadwigerConstant.Nguyen
