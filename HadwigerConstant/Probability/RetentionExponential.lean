import HadwigerConstant.Probability.RetentionAverage
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-! # The exact exponential comparison for later private allocations -/

namespace HadwigerConstant.Probability
open scoped BigOperators Classical
noncomputable section

def limitingRetention (z : ℝ) : ℝ := (1 - Real.exp (-z)) / z

theorem limitingRetention_hasDerivAt {z : ℝ} (hz : 0 < z) :
    HasDerivAt limitingRetention (((z + 1) * Real.exp (-z) - 1) / z ^ 2) z := by
  have hnum : HasDerivAt (fun x : ℝ => 1 - Real.exp (-x)) (Real.exp (-z)) z := by
    convert (hasDerivAt_const z (1 : ℝ)).sub (((hasDerivAt_id z).neg).exp) using 1 <;>
      (try simp only [id_eq, Pi.neg_apply]) <;> first | rfl | ring
  convert hnum.div (hasDerivAt_id z) hz.ne' using 1 <;>
    (try simp only [id_eq]) <;> first | rfl | ring

theorem limitingRetention_deriv_nonpos {z : ℝ} (hz : 0 < z) : deriv limitingRetention z ≤ 0 := by
  rw [(limitingRetention_hasDerivAt hz).deriv]
  apply div_nonpos_of_nonpos_of_nonneg _ (sq_nonneg z)
  have h := mul_le_mul_of_nonneg_right (Real.add_one_le_exp z) (Real.exp_pos (-z)).le
  rw [← Real.exp_add] at h
  simp only [add_neg_cancel, Real.exp_zero] at h
  linarith

/-- The exponential retention ratio decreases with the containing-copy
intensity, exactly as used in the later-stage column. -/
theorem limitingRetention_antitoneOn : AntitoneOn limitingRetention (Set.Ioi 0) := by
  apply antitoneOn_of_deriv_nonpos (convex_Ioi 0)
  · intro z hz
    exact (limitingRetention_hasDerivAt hz).continuousAt.continuousWithinAt
  · intro z hz
    exact (limitingRetention_hasDerivAt (interior_subset hz)).differentiableAt.differentiableWithinAt
  · intro z hz
    exact limitingRetention_deriv_nonpos (interior_subset hz)

theorem limitingRetention_pos {z : ℝ} (hz : 0 < z) : 0 < limitingRetention z := by
  apply div_pos _ hz
  have he : Real.exp (-z) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  linarith

/-- The exact finite-binomial retention is at least its exponential
comparison, with no change in the actual sampling probability. -/
theorem limitingRetention_le_retentionAverage {q : ℕ} (hq : 1 ≤ q) {p : ℝ}
    (hp0 : 0 < p) (hp1 : p ≤ 1) :
    limitingRetention ((q : ℝ) * p) ≤ retentionAverage q p := by
  rw [retentionAverage_formula q hq p hp0]
  unfold limitingRetention
  apply div_le_div_of_nonneg_right _ (mul_nonneg (Nat.cast_nonneg q) hp0.le)
  have hexp : 1 - p ≤ Real.exp (-p) := by linarith [Real.add_one_le_exp (-p)]
  have hpow := pow_le_pow_left₀ (sub_nonneg.mpr hp1) hexp q
  rw [← Real.exp_nat_mul] at hpow
  have heq : (q : ℝ) * -p = -((q : ℝ) * p) := by ring
  rw [heq] at hpow
  linarith

end
end HadwigerConstant.Probability
