import HadwigerConstant.Arithmetic.SmallGraphLaterPrivateRates
import HadwigerConstant.Arithmetic.SmallGraphSurvivalBudget

/-! # Actual rounded-stage retention bounds for every vertex -/

namespace HadwigerConstant.Arithmetic.SmallGraphPrivateRates
open SmallGraphCoefficient SmallGraphConcentration SmallGraphStageParameters SmallGraphLocalRates
open SmallGraphSurvivalBudget Probability
noncomputable section

theorem stageSurvivalBound_le_one {t : ℝ} (ht : 0 < t) (j : ℕ) : stageSurvivalBound j t ≤ 1 := by
  apply Real.exp_le_one_iff.mpr
  apply div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Nat.cast_nonneg _))
  have hR := stageR_pos ht j
  positivity

theorem later_intensity_bound {t : ℝ} (ht : 0 < t) (j : ℕ) :
    (stageQ (j + 2) : ℝ) * stageSurvivalBound (j + 2) t ≤ 1029 * survivalLater := by
  have hy : 0 < stageY (j + 2) t := lt_of_lt_of_le zero_lt_one (one_le_stageY _ _)
  have hq := stageQ_le ht (j + 2)
  have hp := stageSurvivalBound_later_le ht j
  have hp0 : 0 ≤ stageSurvivalBound (j + 2) t := by unfold stageSurvivalBound; positivity
  calc
    _ ≤ (1029 * stageY (j + 2) t ^ 2) * (survivalLater / stageY (j + 2) t ^ 2) :=
      mul_le_mul hq hp hp0 (by positivity)
    _ = 1029 * survivalLater := by field_simp [hy.ne']

theorem stageZeta_pos (j : ℕ) : 0 < stageZeta j := by
  rcases j with _ | _ | j <;> norm_num [stageZeta, zetaZero, zetaOne, zetaLater]

/-- Every actual vertex probability allowed by the paper's rounded
sampling law has the exact strictly better-than-zeta retention ratio. -/
theorem stage_retention_bound {t : ℝ} (ht : 0 < t) (j : ℕ) {pi : ℝ}
    (hpi0 : 0 < pi) (hpi : pi ≤ stageSurvivalBound j t) :
    stageZeta j < retentionAverage (stageQ j) pi := by
  have hpi1 : pi ≤ 1 := hpi.trans (stageSurvivalBound_le_one ht j)
  rcases j with _ | _ | j
  · have hupper : pi ≤ survivalZero := hpi.trans (stageSurvivalBound_zero_le ht)
    have hp1 : survivalZero ≤ 1 := survivalZero_le.trans (by norm_num)
    have havg := retentionAverage_antitone (q := 133) hpi0.le hupper hp1
    have h := initial_retention_zero.trans_le havg
    norm_num only [stageZeta, stageQ, stageD] at ⊢
    exact h
  · have hupper : pi ≤ survivalOne := hpi.trans (stageSurvivalBound_one_le ht)
    have hp1 : survivalOne ≤ 1 := survivalOne_le.trans (by norm_num)
    have havg := retentionAverage_antitone (q := 6973) hpi0.le hupper hp1
    have h := initial_retention_one.trans_le havg
    norm_num only [stageZeta, stageQ, stageD] at ⊢
    exact h
  · have hq : 1 ≤ stageQ (j + 2) := one_le_stageQ _
    have hqpos : 0 < (stageQ (j + 2) : ℝ) := by exact_mod_cast hq
    have hInt : (stageQ (j + 2) : ℝ) * pi ≤ 1029 * survivalLater :=
      (mul_le_mul_of_nonneg_left hpi hqpos.le).trans (later_intensity_bound ht j)
    have hInt0 : 0 < (stageQ (j + 2) : ℝ) * pi := mul_pos hqpos hpi0
    have hMax0 : 0 < 1029 * survivalLater := by unfold survivalLater; positivity
    have h := later_retention_bound.trans_le
      ((limitingRetention_antitoneOn hInt0 hMax0 hInt).trans
        (limitingRetention_le_retentionAverage hq hpi0 hpi1))
    simpa only [stageZeta, show j + 2 ≠ 0 by omega, if_false, show j + 2 ≠ 1 by omega] using h

end
end HadwigerConstant.Arithmetic.SmallGraphPrivateRates
