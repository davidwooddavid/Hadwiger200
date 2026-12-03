import HadwigerConstant.Probability.BernoulliReciprocal
import Mathlib.Algebra.Ring.GeomSum

/-! # Exact retention ratios and their monotonicity -/

namespace HadwigerConstant.Probability
open scoped BigOperators Classical
noncomputable section

/-- The finite geometric average, defined also at success probability zero. -/
def retentionAverage (q : ℕ) (p : ℝ) : ℝ := (∑ h ∈ Finset.range q, (1 - p) ^ h) / q

theorem retentionAverage_formula (q : ℕ) (hq : 1 ≤ q) (p : ℝ) (hp : 0 < p) :
    retentionAverage q p = (1 - (1 - p) ^ q) / ((q : ℝ) * p) := by
  have hq0 : (q : ℝ) ≠ 0 := by exact_mod_cast (show q ≠ 0 by omega)
  have hgeom := geom_sum_mul_neg (1 - p) q
  have hsum : (∑ h ∈ Finset.range q, (1 - p) ^ h) * p = 1 - (1 - p) ^ q := by
    simpa only [sub_sub_cancel] using hgeom
  unfold retentionAverage
  apply (div_eq_div_iff hq0 (mul_ne_zero hq0 hp.ne')).mpr
  calc
    (∑ h ∈ Finset.range q, (1 - p) ^ h) * ((q : ℝ) * p) =
        ((∑ h ∈ Finset.range q, (1 - p) ^ h) * p) * q := by ring
    _ = (1 - (1 - p) ^ q) * q := by rw [hsum]

theorem retentionAverage_zero (q : ℕ) (hq : 1 ≤ q) : retentionAverage q 0 = 1 := by
  have hq0 : (q : ℝ) ≠ 0 := by exact_mod_cast (show q ≠ 0 by omega)
  simp [retentionAverage, hq0]

/-- Increasing another-copy inclusion probability can only decrease the
exact fraction retained by the specified present copy. -/
theorem retentionAverage_antitone {q : ℕ} {p r : ℝ} (_hp : 0 ≤ p) (hpr : p ≤ r) (hr : r ≤ 1) :
    retentionAverage q r ≤ retentionAverage q p := by
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg q)
  apply Finset.sum_le_sum
  intro h _
  exact pow_le_pow_left₀ (by linarith : 0 ≤ 1 - r) (by linarith : 1 - r ≤ 1 - p) h

theorem retentionAverage_nonneg (q : ℕ) {p : ℝ} (hp : p ≤ 1) : 0 ≤ retentionAverage q p := by
  apply div_nonneg _ (Nat.cast_nonneg q)
  exact Finset.sum_nonneg (fun h _ => pow_nonneg (sub_nonneg.mpr hp) h)

end
end HadwigerConstant.Probability
