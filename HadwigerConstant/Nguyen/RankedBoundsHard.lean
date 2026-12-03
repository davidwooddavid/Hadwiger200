import HadwigerConstant.Nguyen.RankedBoundsBasic
import HadwigerConstant.Nguyen.RankedBoundsCorrection

/-! The exact hard-case pointwise rank inequality of Nguyen Claim4.13.
All natural hypotheses and the final strict integer conclusion are retained. -/

set_option autoImplicit false
namespace HadwigerConstant.Nguyen

theorem hard_rank_bound {k d s tau t x y i : ℕ}
    (hk : 1 ≤ k) (hkd : k ≤ 16 * d) (htau : d + s + 1 ≤ tau)
    (hhard : k * d + s * (tau + d + s) < k * s)
    (hi : 1 ≤ i) (htaux : tau ≤ x) (hxk : x < k)
    (hxt : t * (tau + d + s) ≤ x)
    (hy : (t + 1) * y ≤ t * k + x) (hrank : i * x < k * tau) :
    y + i < k + tau + d := by
  have htaupos : 1 ≤ tau := by omega
  by_cases hlarge : (t + 1) * tau ≤ x
  · exact (basic_rank_bound hk htaupos hi htaux hxk hy hrank hlarge).trans_le (by omega)
  have ht : 1 ≤ t := by
    by_contra hn
    have ht0 : t = 0 := by omega
    simp only [ht0, zero_add, one_mul] at hlarge
    omega
  have hkR : 0 < (k : ℝ) := by exact_mod_cast hk
  have hdR : (k : ℝ) / 16 ≤ d := by
    have h : (k : ℝ) ≤ 16 * d := by exact_mod_cast hkd
    linarith
  have htauR : (d : ℝ) + s < tau := by exact_mod_cast htau
  have hhardR : (k : ℝ) * d + (s : ℝ) * ((tau : ℝ) + d + s) < (k : ℝ) * s := by
    exact_mod_cast hhard
  have hdiv : (d : ℝ) + (s : ℝ) * ((tau : ℝ) + ((d : ℝ) + s)) / k < s := by
    have h : (s : ℝ) * ((tau : ℝ) + ((d : ℝ) + s)) / k < (s : ℝ) - d :=
      (div_lt_iff₀ hkR).mpr (by nlinarith only [hhardR])
    linarith
  have hT : 0 < (tau : ℝ) + ((d : ℝ) + s) := by positivity
  have heq8 := (div_le_iff₀ hT).mp
    (final_inequality hkR hdR (Nat.cast_nonneg (α := ℝ) s) htauR hdiv)
  have hc := hard_correction_bound hkR.le
    (show 0 ≤ (d : ℝ) + s by positivity) htauR
    (show (1 : ℝ) ≤ t by exact_mod_cast ht)
    (show (t : ℝ) * ((tau : ℝ) + ((d : ℝ) + s)) ≤ x by
      exact_mod_cast (show t * (tau + (d + s)) ≤ x by simpa only [Nat.add_assoc] using hxt))
    (show (x : ℝ) ≤ k by exact_mod_cast hxk.le) heq8
  have hxpos : 0 < (x : ℝ) := by exact_mod_cast (show 0 < x by omega)
  have htpos : 0 < (t : ℝ) + 1 := by positivity
  have hyR : ((t : ℝ) + 1) * y ≤ (t : ℝ) * k + x := by exact_mod_cast hy
  have hrankR : (i : ℝ) * x < (k : ℝ) * tau := by exact_mod_cast hrank
  have h1 := mul_le_mul_of_nonneg_right hyR hxpos.le
  have h2 := mul_lt_mul_of_pos_left hrankR htpos
  have hscaled : (x : ℝ) * ((t : ℝ) + 1) * ((y : ℝ) + i) <
      (x : ℝ) * ((t : ℝ) + 1) * ((k : ℝ) + tau + d) := by
    nlinarith only [hc, h1, h2]
  have hfinal := (mul_lt_mul_iff_right₀ (mul_pos hxpos htpos)).mp hscaled
  exact_mod_cast hfinal

end HadwigerConstant.Nguyen
