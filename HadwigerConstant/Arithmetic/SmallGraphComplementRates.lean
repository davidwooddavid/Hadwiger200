import HadwigerConstant.Arithmetic.SmallGraphStagePrivateRates
import HadwigerConstant.Probability.PowerSurvival

/-! # Exact unused-vertex survival at the actual rounded stages -/

namespace HadwigerConstant.Arithmetic.SmallGraphPrivateRates
open SmallGraphCoefficient SmallGraphConcentration SmallGraphStageParameters SmallGraphLocalRates
open SmallGraphSurvivalBudget Probability
noncomputable section

lemma later_probability_bound {t : ℝ} (ht : 0 < t) (j : ℕ) :
    stageSurvivalBound (j + 2) t ≤ rhoTwo ^ 2 * survivalLater := by
  apply (stageSurvivalBound_later_le ht j).trans
  rw [stageY_later ht]
  have hpow : (1 : ℝ) ≤ 9 ^ j := one_le_pow₀ (by norm_num)
  have hsurv : 0 ≤ survivalLater := (Real.exp_pos _).le
  have hrho : 0 < rhoTwo := by norm_num [rhoTwo]
  apply (div_le_iff₀ (by positivity : 0 < ((9 : ℝ) ^ j / rhoTwo) ^ 2)).mpr
  norm_num [rhoTwo] at ⊢
  nlinarith [sq_nonneg ((9 : ℝ) ^ j - 1)]

/-- The probability of belonging to none of the actual q independent
copies exceeds eta+delta, for every permitted vertex marginal. -/
theorem stage_complement_survival {t : ℝ} (ht : 0 < t) (j : ℕ) {p : ℝ}
    (hp0 : 0 ≤ p) (hp : p ≤ stageSurvivalBound j t) :
    stageEta j + deviation < (1 - p) ^ stageQ j := by
  rcases j with _ | _ | j
  · have hupper := hp.trans (stageSurvivalBound_zero_le ht)
    have hnonneg : 0 ≤ 1 - survivalZero := by
      have h := survivalZero_le
      linarith
    have hpow := pow_le_pow_left₀ hnonneg (show 1 - survivalZero ≤ 1 - p by linarith) 133
    have h := initial_survival_zero.trans_le hpow
    convert h using 1 <;> (norm_num [stageEta, stageQ, stageD] <;> congr!)
  · have hupper := hp.trans (stageSurvivalBound_one_le ht)
    have hnonneg : 0 ≤ 1 - survivalOne := by
      have h := survivalOne_le
      linarith
    have hpow := pow_le_pow_left₀ hnonneg (show 1 - survivalOne ≤ 1 - p by linarith) 6973
    have h := initial_survival_one.trans_le hpow
    convert h using 1 <;> (norm_num [stageEta, stageQ, stageD] <;> congr!)
  · have hpmax := hp.trans (later_probability_bound ht j)
    have hmax1 : rhoTwo ^ 2 * survivalLater < 1 := by
      have h := survivalLater_le
      have hpos : 0 ≤ survivalLater := (Real.exp_pos _).le
      norm_num [rhoTwo]
      nlinarith
    have hp1 : p < 1 := hpmax.trans_lt hmax1
    have hint : (stageQ (j + 2) : ℝ) * p ≤ 1029 * survivalLater :=
      (mul_le_mul_of_nonneg_left hp (Nat.cast_nonneg _)).trans (later_intensity_bound ht j)
    have hrat : ((stageQ (j + 2) : ℝ) * p) / (1 - p) ≤
        (1029 * survivalLater) / (1 - rhoTwo ^ 2 * survivalLater) := by
      apply div_le_div₀ (mul_nonneg (by norm_num : (0 : ℝ) ≤ 1029) (show 0 ≤ survivalLater from (Real.exp_pos _).le)) hint
        (show 0 < 1 - rhoTwo ^ 2 * survivalLater by linarith)
      linarith
    have hexp := Real.exp_le_exp.mpr (neg_le_neg hrat)
    have hpow := exp_neg_div_le_one_sub_pow hp0 hp1 (stageQ (j + 2))
    rw [neg_div] at hpow
    have h := later_survival_bound.trans_le (hexp.trans hpow)
    simpa only [stageEta, show j + 2 ≠ 0 by omega, if_false, show j + 2 ≠ 1 by omega] using h

end
end HadwigerConstant.Arithmetic.SmallGraphPrivateRates
