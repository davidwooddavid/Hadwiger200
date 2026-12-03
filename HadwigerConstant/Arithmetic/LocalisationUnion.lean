import HadwigerConstant.Arithmetic.SmallGraphStageParameters

/-!
# The finite-family probability bound needed for localisation

Only the separators and leaves of the one fixed decomposition tree are
needed here. Its at most `2n²+1` events, each of failure probability at most
`2 exp(-t^(1/3))`, have total failure probability strictly below one.
-/

namespace HadwigerConstant.Arithmetic.LocalisationUnion

open SmallGraphConcentration SmallGraphStageParameters

noncomputable section

/-- The local part of paper `sg:union-bounds`, sufficient to select the
simultaneously good separators and leaves in `sg:localisation`. -/
theorem localisation_failure_budget_lt_one {t n : ℝ} (ht : 0 < t)
    (hu : 740 ≤ Real.log t) (hn0 : 0 ≤ n) (hn : n ≤ t ^ (6 / 5 : ℝ)) :
    2 * (2 * n ^ 2 + 1) * Real.exp (-t ^ (1 / 3 : ℝ)) < 1 := by
  have ht1 := one_le_t ht hu
  have ht6 : 6 < t := by
    have he := twenty_thousand_mul_le_exp hu
    rw [Real.exp_log ht] at he
    linarith
  have hn2 : n ≤ t ^ (2 : ℕ) := by
    apply hn.trans
    simpa only [Real.rpow_two] using Real.rpow_le_rpow_of_exponent_le ht1
      (by norm_num : (6 / 5 : ℝ) ≤ 2)
  have hpower : 5 * Real.log t ≤ t ^ (1 / 3 : ℝ) := by
    have hu0 : 0 ≤ Real.log t := by linarith
    have he := Real.pow_div_factorial_le_exp (Real.log t / 3) (by positivity) 2
    norm_num [Nat.factorial] at he
    have hmul := mul_le_mul_of_nonneg_right (show (90 : ℝ) ≤ Real.log t by linarith) hu0
    rw [Real.rpow_def_of_pos ht]
    have hexp : Real.exp (Real.log t / 3) = Real.exp (Real.log t * (1 / 3 : ℝ)) := by congr 1; ring
    rw [hexp] at he
    nlinarith
  have hexp : t ^ (5 : ℕ) ≤ Real.exp (t ^ (1 / 3 : ℝ)) := by
    rw [← Real.rpow_natCast, Real.rpow_def_of_pos ht]
    apply Real.exp_le_exp.mpr
    nlinarith
  have ht4 : (1 : ℝ) ≤ t ^ (4 : ℕ) := one_le_pow₀ ht1
  have hn4 : n ^ 2 ≤ t ^ (4 : ℕ) := by
    calc
      _ ≤ (t ^ (2 : ℕ)) ^ 2 := by gcongr
      _ = _ := by ring
  have hnum : 2 * (2 * n ^ 2 + 1) < Real.exp (t ^ (1 / 3 : ℝ)) := by
    apply lt_of_lt_of_le _ hexp
    have hm := mul_pos (show 0 < t - 6 by linarith) (show 0 < t ^ (4 : ℕ) by positivity)
    have ht5 : t ^ (5 : ℕ) = t ^ (4 : ℕ) * t := by ring
    rw [ht5]
    nlinarith
  rw [Real.exp_neg, ← div_eq_mul_inv]
  exact (div_lt_one (Real.exp_pos _)).mpr hnum

end

end HadwigerConstant.Arithmetic.LocalisationUnion
