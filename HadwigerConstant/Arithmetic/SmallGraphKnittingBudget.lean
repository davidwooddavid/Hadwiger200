import HadwigerConstant.Arithmetic.SmallGraphPrivateOrder

/-! # Actual stage budgets for the final knitting of private branches -/

namespace HadwigerConstant.Arithmetic.SmallGraphPrivateRates
open SmallGraphCoefficient SmallGraphConcentration SmallGraphStageParameters SmallGraphLocalRates
noncomputable section
set_option maxHeartbeats 1000000

lemma later_plane_bound {t : ℝ} (ht : 0 < t) (j : ℕ) :
    (stageD (j + 2) : ℝ) + 1 ≤ 730 * rhoTwo * stageY (j + 2) t ∧
      1 ≤ rhoTwo * stageY (j + 2) t := by
  rw [stageY_later ht]
  have hd : (stageD (j + 2) : ℝ) = 729 * (9 : ℝ)^j := by
    simp only [stageD, show j + 2 ≠ 0 by omega, if_false, show j + 2 ≠ 1 by omega]
    rw [show j + 2 + 1 = j + 3 by omega, pow_add]
    norm_num
    ring
  rw [hd]
  have hp : (1 : ℝ) ≤ 9^j := one_le_pow₀ (by norm_num)
  norm_num [rhoTwo]
  constructor <;> linarith

/-- The smallest exact degree-coefficient margin in the three source
columns exceeds90delta. The actual ceilings only improve this bound. -/
lemma stage_degree_margin {t : ℝ} (ht : 0 < t) (j : ℕ) :
    (6 * ((stageD j : ℝ) + 1) + 4) * t + 90 * deviation * t ≤
      stageEta j * (stageK j t : ℝ) := by
  rcases j with _ | _ | j
  · have hc : degreeZero * t ≤ (stageK 0 t : ℝ) := Nat.le_ceil _
    have hη : 0 ≤ etaZero := by norm_num [etaZero]
    have hm := mul_le_mul_of_nonneg_left hc hη
    norm_num [stageD, stageEta, etaZero, degreeZero, deviation] at ⊢ hm
    nlinarith
  · have hc : degreeOne * t ≤ (stageK 1 t : ℝ) := Nat.le_ceil _
    have hη : 0 ≤ etaOne := by norm_num [etaOne]
    have hm := mul_le_mul_of_nonneg_left hc hη
    norm_num [stageD, stageEta, etaOne, degreeOne, deviation] at ⊢ hm
    nlinarith
  · have hc : degreeLater * t * stageY (j + 2) t ≤ (stageK (j + 2) t : ℝ) := by
      simp only [stageK, show j + 2 ≠ 0 by omega, if_false, show j + 2 ≠ 1 by omega]
      exact Nat.le_ceil _
    have hη : 0 ≤ etaLater := by norm_num [etaLater]
    have hm := mul_le_mul_of_nonneg_left hc hη
    have hd := later_plane_bound ht j
    have hy := one_le_stageY (j + 2) t
    have hcoeff : (6 * 730 + 4) * rhoTwo + 90 * deviation ≤ etaLater * degreeLater := by
      norm_num [rhoTwo, deviation, etaLater, degreeLater]
    have hmul := mul_le_mul_of_nonneg_right hcoeff (show 0 ≤ t * stageY (j + 2) t by positivity)
    have hcap := mul_le_mul_of_nonneg_right hd.1 ht.le
    have hinv := mul_le_mul_of_nonneg_right hd.2 ht.le
    have hround := mul_le_mul_of_nonneg_left hy (show 0 ≤ 90 * deviation * t by norm_num [deviation]; positivity)
    simp only [stageEta, show j + 2 ≠ 0 by omega, if_false, show j + 2 ≠ 1 by omega]
    nlinarith

/-- All additive knitting terms are absorbed on the actual stage domain. -/
theorem stage_knitting_degree_budget {t : ℝ} (ht : 0 < t) (hu : 740 ≤ Real.log t) (j : ℕ)
    (hr : t / (10000 * Real.log t) ≤ stageR j t) :
    6 * (((stageD j : ℝ) + 1) * t) + 4 * t + 6 * ((stageD j : ℝ) + 1) + 20 ≤
      stageEta j * (stageK j t : ℝ) := by
  have hmargin := stage_degree_margin ht j
  have hround := private_rounding ht hu j hr
  have hR := stageR_le_two_mul ht j
  have hd : (0 : ℝ) ≤ stageD j := Nat.cast_nonneg _
  have hδ : 0 < deviation := by norm_num [deviation]
  have hAdd : 6 * ((stageD j : ℝ) + 1) + 20 ≤ 90 * deviation * t := by
    nlinarith
  nlinarith

end
end HadwigerConstant.Arithmetic.SmallGraphPrivateRates
