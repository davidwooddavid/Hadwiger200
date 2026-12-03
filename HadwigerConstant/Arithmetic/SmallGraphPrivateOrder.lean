import HadwigerConstant.Arithmetic.SmallGraphStagePrivateRates

/-! # The exact private clique order, including all ceilings -/

namespace HadwigerConstant.Arithmetic.SmallGraphPrivateRates
open SmallGraphCoefficient SmallGraphConcentration SmallGraphStageParameters SmallGraphLocalRates
noncomputable section
set_option maxHeartbeats 1000000

/-- The number of labels assigned to one plane point in the manuscript. -/
def stageNu (j : ℕ) (t : ℝ) : ℕ := Nat.ceil (t / stageQ j)

lemma stageD_lt (ht : 0 < t) (j : ℕ) : (stageD j : ℝ) < 33 * stageY j t := by
  rcases j with _ | _ | j
  · rw [stageY_zero ht]
    norm_num [stageD]
  · rw [stageY_one ht]
    norm_num [stageD, rhoOne]
  · rw [stageY_later ht]
    have hd : (stageD (j + 2) : ℝ) = 729 * (9 : ℝ) ^ j := by
      simp only [stageD, show j + 2 ≠ 0 by omega, if_false, show j + 2 ≠ 1 by omega]
      rw [show j + 2 + 1 = j + 3 by omega, pow_add]
      norm_num
      ring
    rw [hd]
    have hp : (0 : ℝ) < 9 ^ j := by positivity
    norm_num [rhoTwo]
    nlinarith

lemma private_rounding_polynomial {u : ℝ} (hu : 740 ≤ u) :
    (330000 * u + 1) * (10000 * u) < deviation * Real.exp u := by
  have hu0 : 0 < u := by linarith
  have hpow : (740 : ℝ) ^ 10 ≤ u ^ 10 := pow_le_pow_left₀ (by norm_num) hu _
  have hpoly : (330000 * u + 1) * (10000 * u) <
      deviation * ((740 : ℝ) ^ 10 * u ^ 2 / (Nat.factorial 12 : ℝ)) := by
    norm_num [deviation, Nat.factorial]
    nlinarith [sq_nonneg (u - 740)]
  apply hpoly.trans_le
  apply mul_le_mul_of_nonneg_left _ (by norm_num [deviation])
  calc
    (740 : ℝ) ^ 10 * u ^ 2 / (Nat.factorial 12 : ℝ) ≤
        u ^ 10 * u ^ 2 / (Nat.factorial 12 : ℝ) := by gcongr
    _ = u ^ 12 / (Nat.factorial 12 : ℝ) := by ring
    _ ≤ Real.exp u := Real.pow_div_factorial_le_exp u hu0.le 12

lemma private_rounding {t : ℝ} (ht : 0 < t) (hu : 740 ≤ Real.log t) (j : ℕ)
    (hr : t / (10000 * Real.log t) ≤ stageR j t) :
    (stageD j : ℝ) + 1 < deviation * stageR j t := by
  have hu0 : 0 < 10000 * Real.log t := by linarith
  have hd := (stageD_lt ht j).trans_le
    (mul_le_mul_of_nonneg_left (stageY_le_log ht hu j hr) (by norm_num : (0 : ℝ) ≤ 33))
  have hpoly := private_rounding_polynomial hu
  rw [Real.exp_log ht] at hpoly
  have hcut := (div_le_iff₀ hu0).mp hr
  have hδ : 0 < deviation := by norm_num [deviation]
  nlinarith

lemma stageD_pos (j : ℕ) : 0 < stageD j := by
  unfold stageD
  split_ifs <;> positivity

lemma private_unrounded_order {t : ℝ} (ht : 0 < t) (j : ℕ) :
    ((stageD j : ℝ) + 1) * t / (stageQ j : ℝ) ≤ stageMu j * stageR j t := by
  rcases j with _ | _ | j
  · norm_num [stageD, stageQ, stageMu, stageR]
    ring_nf
    exact le_rfl
  · norm_num [stageD, stageQ, stageMu, stageR, rhoOne]
    ring_nf
    exact le_rfl
  · have hd : (stageD (j + 2) : ℝ) = 729 * (9 : ℝ) ^ j := by
      simp only [stageD, show j + 2 ≠ 0 by omega, if_false, show j + 2 ≠ 1 by omega]
      rw [show j + 2 + 1 = j + 3 by omega, pow_add]
      norm_num
      ring
    have hd0 : (0 : ℝ) < stageD (j + 2) := by exact_mod_cast stageD_pos (j + 2)
    have hq0 : (0 : ℝ) < stageQ (j + 2) := by exact_mod_cast one_le_stageQ (j + 2)
    have hq : (stageQ (j + 2) : ℝ) = (stageD (j + 2) : ℝ)^2 + stageD (j + 2) + 1 := by
      simp only [stageQ, Nat.cast_add, Nat.cast_pow, Nat.cast_one]
    have hlt : ((stageD (j + 2) : ℝ) + 1) * t / (stageQ (j + 2) : ℝ) <
        t / (stageD (j + 2) : ℝ) := by
      apply (div_lt_div_iff₀ hq0 hd0).mpr
      rw [hq]
      nlinarith
    apply hlt.le.trans_eq
    rw [hd]
    simp only [stageMu, stageR, show j + 2 ≠ 0 by omega, if_false,
      show j + 2 ≠ 1 by omega, show j + 1 + 1 - 2 = j by omega]
    field_simp [(by positivity : (9 : ℝ)^j ≠ 0), (by norm_num [rhoTwo] : rhoTwo ≠ 0)]

/-- The source's private model order is strictly below (mu+delta)r,
including the rounding in nu. -/
theorem private_order_lt {t : ℝ} (ht : 0 < t) (hu : 740 ≤ Real.log t) (j : ℕ)
    (hr : t / (10000 * Real.log t) ≤ stageR j t) :
    (((stageD j + 1) * stageNu j t : ℕ) : ℝ) <
      (stageMu j + deviation) * stageR j t := by
  have hq0 : (0 : ℝ) < stageQ j := by exact_mod_cast one_le_stageQ j
  have hceil := Nat.ceil_lt_add_one (show 0 ≤ t / (stageQ j : ℝ) by positivity)
  change (stageNu j t : ℝ) < _ at hceil
  have hd0 : 0 < (stageD j : ℝ) + 1 := by positivity
  have hmain := private_unrounded_order ht j
  have hround := private_rounding ht hu j hr
  have hmain' : ((stageD j : ℝ) + 1) * (t / (stageQ j : ℝ)) ≤ stageMu j * stageR j t := by
    simpa only [mul_div_assoc] using hmain
  push_cast
  have hm := mul_lt_mul_of_pos_left hceil hd0
  nlinarith

end
end HadwigerConstant.Arithmetic.SmallGraphPrivateRates
