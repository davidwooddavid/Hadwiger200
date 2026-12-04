import Mathlib.Data.Real.Basic
import Mathlib.Tactic

/-!
# Nguyen's final real-variable inequality

This is equation (8) in Section 4.3 of Nguyen, arXiv:2206.00561v2.
The paper's AM–GM estimates can be combined into a quadratic certificate.
The two completed squares below prove the same numerical implication without
introducing square roots or splitting the range of `d + s`.
-/

namespace HadwigerConstant.Nguyen

/-- The numerical barrier used in Nguyen's equation (8). -/
theorem final_barrier {k d s : ℝ} (hk : 0 ≤ k) (hd : k / 16 ≤ d) :
    0 ≤ 4 * s ^ 2 - k * (s - d) := by
  have h := mul_nonneg hk (sub_nonneg.mpr hd)
  nlinarith [sq_nonneg (s - k / 8)]

/-- The upper endpoint in the hard case lies before the quadratic's minimum. -/
theorem final_vertex_barrier {k d s : ℝ} (hk : 0 ≤ k) (hd : k / 16 ≤ d) :
    0 ≤ 2 * s ^ 2 - k * s + 2 * k * d := by
  have h := mul_nonneg hk (sub_nonneg.mpr hd)
  nlinarith [sq_nonneg (s - k / 4)]

/-- Equation (8), with exactly the sufficient hard-case hypotheses used by the
palette argument. The inequality is proved by the quadratic obtained after
multiplying by the positive denominator `tprime + (d + s)`. -/
theorem final_inequality {k d s tprime : ℝ}
    (hk : 0 < k) (hd : k / 16 ≤ d) (hs : 0 ≤ s)
    (ht : d + s < tprime)
    (hhard : d + s * (tprime + (d + s)) / k < s) :
    ((k - (tprime + (d + s))) * (tprime - (d + s))) /
        (tprime + (d + s)) ≤ 2 * d := by
  let T := tprime + (d + s)
  have hdpos : 0 < d := lt_of_lt_of_le (by positivity : 0 < k / 16) hd
  have hT : 0 < T := by dsimp [T]; linarith
  have hst : 0 ≤ s * T / k := div_nonneg (mul_nonneg hs hT.le) hk.le
  have hsd : d < s := by linarith
  have hspos : 0 < s := lt_trans hdpos hsd
  have hhard' : d * k + s * T < s * k := by
    have h := (div_lt_iff₀ hk).mp (show s * T / k < s - d by
      dsimp [T]; linarith)
    nlinarith
  let L := k * (s - d) / s
  have hTL : T < L := by
    apply (lt_div_iff₀ hspos).mpr
    nlinarith
  have hvertex : 2 * L ≤ k + 2 * s := by
    apply (mul_le_mul_iff_left₀ hspos).mp
    have hLs : s * L = k * (s - d) := by dsimp [L]; field_simp
    have h := final_vertex_barrier hk.le hd (s := s)
    nlinarith
  have hPL : 0 ≤ L ^ 2 - (k + 2 * s) * L + 2 * k * (d + s) := by
    have hcert := mul_nonneg (mul_nonneg hk.le hdpos.le)
      (final_barrier hk.le hd (s := s))
    have hid :
        s ^ 2 * (L ^ 2 - (k + 2 * s) * L + 2 * k * (d + s)) =
          k * d * (4 * s ^ 2 - k * (s - d)) := by
      dsimp [L]
      field_simp
      ring
    have hs2 : 0 < s ^ 2 := sq_pos_of_pos hspos
    nlinarith
  have hPT : 0 ≤ T ^ 2 - (k + 2 * s) * T + 2 * k * (d + s) := by
    have hdiff : 0 ≤ (L - T) * (k + 2 * s - L - T) := by
      apply mul_nonneg (by linarith) (by linarith)
    nlinarith
  apply (div_le_iff₀ hT).mpr
  dsimp [T] at hPT ⊢
  nlinarith

end HadwigerConstant.Nguyen
