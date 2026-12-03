import HadwigerConstant.Arithmetic.SmallGraphLocalRates

/-!
# The actual rounded connectivity times survival bound

This verifies `kp ≤ θr` immediately before paper `sg:concentration`. The
sample-count ceiling yields the advertised exponential survival rates, and
the connectivity ceiling costs at most the paper's `δt` rounding allowance.
-/

namespace HadwigerConstant.Arithmetic.SmallGraphSurvivalBudget

open SmallGraphCoefficient SmallGraphConcentration SmallGraphStageParameters SmallGraphLocalRates

noncomputable section

/-- The exact sample count gives the coefficient survival bound in every stage. -/
theorem stageSurvivalBound_le_coefficient {t : ℝ} (ht : 0 < t) (j : ℕ) :
    stageSurvivalBound j t ≤ Real.exp (-sampleCoefficient j (stageY j t)) := by
  have hR := stageR_pos ht j
  have hN : 1000001 * stageR j t * sampleCoefficient j (stageY j t) ≤ (stageN j t : ℝ) := Nat.le_ceil _
  have hdiv : sampleCoefficient j (stageY j t) ≤ (stageN j t : ℝ) / (1000001 * stageR j t) := by
    apply (le_div_iff₀ (by positivity : 0 < 1000001 * stageR j t)).mpr
    simpa only [mul_comm] using hN
  apply Real.exp_le_exp.mpr
  rw [neg_div]
  exact neg_le_neg hdiv

/-- The first actual stage has survival bound at most `p₀`. -/
theorem stageSurvivalBound_zero_le {t : ℝ} (ht : 0 < t) :
    stageSurvivalBound 0 t ≤ survivalZero := by
  simpa [sampleCoefficient, survivalZero] using stageSurvivalBound_le_coefficient ht 0

/-- The second actual stage has survival bound at most `p₁`. -/
theorem stageSurvivalBound_one_le {t : ℝ} (ht : 0 < t) :
    stageSurvivalBound 1 t ≤ survivalOne := by
  simpa [sampleCoefficient, survivalOne]
    using stageSurvivalBound_le_coefficient ht 1

/-- Every later actual stage has survival bound at most `p₂/y²`. -/
theorem stageSurvivalBound_later_le {t : ℝ} (ht : 0 < t) (j : ℕ) :
    stageSurvivalBound (j + 2) t ≤ survivalLater / (stageY (j + 2) t) ^ 2 := by
  have hy0 : 0 < stageY (j + 2) t := lt_of_lt_of_le zero_lt_one (one_le_stageY _ _)
  apply (stageSurvivalBound_le_coefficient ht (j + 2)).trans_eq
  simp only [sampleCoefficient, show j + 2 ≠ 0 by omega, if_false, show j + 2 ≠ 1 by omega]
  rw [show -(laterStageCoefficient + 2 * Real.log (stageY (j + 2) t)) =
    -laterStageCoefficient - (Real.log (stageY (j + 2) t) + Real.log (stageY (j + 2) t)) by ring]
  rw [Real.exp_sub, Real.exp_add, Real.exp_log hy0]
  dsimp [survivalLater]
  ring

/-- The manuscript's large-t threshold absorbs the rounding in k. -/
theorem one_le_deviation_mul_t {t : ℝ} (ht : 0 < t) (hu : 740 ≤ Real.log t) :
    1 ≤ deviation * t := by
  have hbig := EntryMargins.exp_740_gt_arithmetic_threshold
  have htbig : Real.exp 740 ≤ t := by
    simpa only [Real.exp_log ht] using Real.exp_le_exp.mpr hu
  norm_num [deviation] at ⊢
  linarith

/-- The sole ceiling estimate used for all three connectivity parameters. -/
theorem ceil_degree_mul_le (D x : ℝ) (hD : 0 ≤ D) (hx : 0 ≤ x)
    (hround : 1 ≤ deviation * x) :
    (Nat.ceil (D * x) : ℝ) ≤ (D + deviation) * x := by
  have h := (Nat.ceil_lt_add_one (mul_nonneg hD hx)).le
  nlinarith

/-- The exact actual-stage loss bound `kp ≤ θr` preceding `sg:concentration`. -/
theorem stageK_mul_survival_le {t : ℝ} (ht : 0 < t) (hu : 740 ≤ Real.log t) (j : ℕ) :
    (stageK j t : ℝ) * stageSurvivalBound j t ≤ stageTheta j * stageR j t := by
  have hround := one_le_deviation_mul_t ht hu
  have hsurv0 : 0 ≤ stageSurvivalBound j t := by dsimp [stageSurvivalBound]; positivity
  rcases j with _ | _ | j
  · have hk : (stageK 0 t : ℝ) ≤ (degreeZero + deviation) * t := by
      simpa [stageK] using ceil_degree_mul_le degreeZero t
        (by norm_num [degreeZero]) ht.le hround
    calc
      _ ≤ ((degreeZero + deviation) * t) * survivalZero := by
        exact mul_le_mul hk (stageSurvivalBound_zero_le ht) hsurv0
          (by norm_num [degreeZero, deviation]; positivity)
      _ = _ := by simp [stageTheta, stageR, thetaZero]; ring
  · have hk : (stageK 1 t : ℝ) ≤ (degreeOne + deviation) * t := by
      simpa [stageK] using
        ceil_degree_mul_le degreeOne t (by norm_num [degreeOne]) ht.le hround
    calc
      _ ≤ ((degreeOne + deviation) * t) * survivalOne := by
        exact mul_le_mul hk (stageSurvivalBound_one_le ht) hsurv0
          (by norm_num [degreeOne, deviation]; positivity)
      _ = _ := by
        simp only [stageTheta, stageR, show (1 : ℕ) ≠ 0 by decide, if_false, if_true, thetaOne]
        field_simp [(by norm_num [rhoOne] : rhoOne ≠ 0)]
  · have hy := one_le_stageY (j + 2) t
    have hroundy : 1 ≤ deviation * (t * stageY (j + 2) t) := by nlinarith
    have hk : (stageK (j + 2) t : ℝ) ≤
        (degreeLater + deviation) * (t * stageY (j + 2) t) := by
      simpa only [stageK, show j + 2 ≠ 0 by omega, if_false, show j + 2 ≠ 1 by omega, mul_assoc] using
        ceil_degree_mul_le degreeLater (t * stageY (j + 2) t)
          (by norm_num [degreeLater]) (by positivity) hroundy
    calc
      _ ≤ ((degreeLater + deviation) * (t * stageY (j + 2) t)) *
          (survivalLater / stageY (j + 2) t ^ 2) := by
        exact mul_le_mul hk (stageSurvivalBound_later_le ht j) hsurv0
          (by norm_num [degreeLater, deviation]; positivity)
      _ = _ := by
        simp only [Nat.add_assoc, show (1 : ℕ) + 1 = 2 by decide, stageTheta, stageR,
          show j + 2 ≠ 0 by omega, if_false, show j + 2 ≠ 1 by omega,
          Nat.add_sub_cancel, thetaLater]
        rw [stageY_later ht]
        field_simp [(by norm_num [rhoTwo] : rhoTwo ≠ 0)]

end

end HadwigerConstant.Arithmetic.SmallGraphSurvivalBudget
