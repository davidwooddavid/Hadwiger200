import Mathlib

/-! # Exact logarithmic lower bound for finite-copy survival -/

namespace HadwigerConstant.Probability
noncomputable section

/-- The logarithmic estimate used for later private-set complements. -/
theorem neg_div_one_sub_le_log {p : ℝ} (_hp0 : 0 ≤ p) (hp1 : p < 1) :
    -p / (1 - p) ≤ Real.log (1 - p) := by
  have ha : 0 < 1 - p := by linarith
  have h := Real.log_le_sub_one_of_pos (inv_pos.mpr ha)
  rw [Real.log_inv] at h
  have heq : (1 - p)⁻¹ - 1 = p / (1 - p) := by field_simp; ring
  rw [heq] at h
  simpa only [neg_div, neg_neg] using neg_le_neg h

/-- A finite family of independent copy-survival probabilities retains
at least this exact exponential lower bound. -/
theorem exp_neg_div_le_one_sub_pow {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p < 1) (q : ℕ) :
    Real.exp (-((q : ℝ) * p) / (1 - p)) ≤ (1 - p) ^ q := by
  have h := mul_le_mul_of_nonneg_left (neg_div_one_sub_le_log hp0 hp1) (Nat.cast_nonneg q)
  have hExp := Real.exp_le_exp.mpr h
  rw [Real.exp_nat_mul (Real.log (1 - p)) q, Real.exp_log (by linarith : 0 < 1 - p)] at hExp
  have heq : (q : ℝ) * (-p / (1 - p)) = -((q : ℝ) * p) / (1 - p) := by ring
  simpa only [heq] using hExp

end
end HadwigerConstant.Probability
