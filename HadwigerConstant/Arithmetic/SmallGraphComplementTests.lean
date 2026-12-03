import HadwigerConstant.Arithmetic.SmallGraphComplementRates

/-! # Exact degree and threshold gaps for the complement tests -/

namespace HadwigerConstant.Arithmetic.SmallGraphPrivateRates
open SmallGraphCoefficient SmallGraphConcentration SmallGraphStageParameters SmallGraphLocalRates
noncomputable section

lemma stageR_le_stageK {t : ℝ} (ht : 0 < t) (j : ℕ) : stageR j t ≤ (stageK j t : ℝ) := by
  have hR := stageR_le_two_mul ht j
  rcases j with _ | _ | j
  · have hc : degreeZero * t ≤ (stageK 0 t : ℝ) := Nat.le_ceil _
    norm_num [degreeZero] at hc
    linarith
  · have hc : degreeOne * t ≤ (stageK 1 t : ℝ) := Nat.le_ceil _
    norm_num [degreeOne] at hc
    linarith
  · have hc : degreeLater * t * stageY (j + 2) t ≤ (stageK (j + 2) t : ℝ) := by
      simp only [stageK, show j + 2 ≠ 0 by omega, if_false, show j + 2 ≠ 1 by omega]
      exact Nat.le_ceil _
    have hy := one_le_stageY (j + 2) t
    norm_num [degreeLater] at hc
    nlinarith

lemma stageEta_bounds (j : ℕ) : (88 / 100 : ℝ) ≤ stageEta j ∧ stageEta j + deviation < 1 := by
  rcases j with _ | _ | j <;> norm_num [stageEta, etaZero, etaOne, etaLater, deviation]

lemma neighbour_test_gap {t : ℝ} (ht : 0 < t) (j : ℕ) :
    (stageK j t : ℝ) * (1 - stageEta j - deviation) + deviation * stageR j t ≤
      (1 - stageEta j) * stageK j t := by
  have hk := stageR_le_stageK ht j
  have hδ : 0 < deviation := by norm_num [deviation]
  nlinarith

lemma matching_test_gap {t x : ℝ} (ht : 0 < t) (j : ℕ)
    (hx0 : 0 ≤ x) (hx : x ≤ 2 * (stageK j t : ℝ) / 3) :
    x * (1 - stageEta j - deviation) + deviation * stageR j t ≤ (stageK j t : ℝ) / 10 := by
  have hk := stageR_le_stageK ht j
  have hη := stageEta_bounds j
  have hmean : x * (1 - stageEta j - deviation) ≤ x * (12 / 100 : ℝ) := by
    apply mul_le_mul_of_nonneg_left _ hx0
    have hδ : 0 < deviation := by norm_num [deviation]
    linarith
  have hmain : x * (12 / 100 : ℝ) ≤ (stageK j t : ℝ) * (8 / 100 : ℝ) := by linarith
  have hδ : deviation ≤ (2 / 100 : ℝ) := by norm_num [deviation]
  have htail := mul_le_mul_of_nonneg_left hk (show 0 ≤ deviation by norm_num [deviation])
  have htail' := mul_le_mul_of_nonneg_right hδ (Nat.cast_nonneg (stageK j t))
  linarith

end
end HadwigerConstant.Arithmetic.SmallGraphPrivateRates
