import HadwigerConstant.Arithmetic.SmallGraphCoefficient

/-!
# The exact final bin-failure estimate in sg:small

The source coefficient6*10^-18 dominates exp(0.9 log t). Its exponential
tail then dominates all vertex/batch pairs throughout log t>=740.
-/

namespace HadwigerConstant.Arithmetic.SmallGraphBinFailure
open SmallGraphCoefficient
noncomputable section
set_option maxHeartbeats 4000000

def minimumCoefficient : ℝ := 6 / 10^18

lemma polynomial_exponential_gap {u : ℝ} (hu : 740 ≤ u) :
    u^2 ≤ minimumCoefficient * Real.exp (u/10) := by
  have hu0 : 0 ≤ u := by linarith
  have hc : (1 : ℝ) ≤ minimumCoefficient * (1/10 : ℝ)^60 * 740^58 / (Nat.factorial 60 : ℝ) := by
    norm_num [minimumCoefficient, Nat.factorial]
  calc
    _ = 1*u^2 := by ring
    _ ≤ (minimumCoefficient * (1/10 : ℝ)^60 * 740^58 / (Nat.factorial 60 : ℝ))*u^2 :=
      mul_le_mul_of_nonneg_right hc (sq_nonneg u)
    _ ≤ (minimumCoefficient * (1/10 : ℝ)^60 * u^58 / (Nat.factorial 60 : ℝ))*u^2 := by
      dsimp [minimumCoefficient]
      gcongr
    _ = minimumCoefficient * ((u/10)^60 / (Nat.factorial 60 : ℝ)) := by ring
    _ ≤ minimumCoefficient * Real.exp (u/10) := mul_le_mul_of_nonneg_left
      (Real.pow_div_factorial_le_exp _ (by positivity) 60) (by norm_num [minimumCoefficient])

lemma bin_exponent_growth {t : ℝ} (ht : 0 < t) (hu : 740 ≤ Real.log t) :
    Real.exp (9 * Real.log t / 10) ≤ minimumCoefficient * t / (Real.log t)^2 := by
  have hu0 : 0 < Real.log t := by linarith
  apply (le_div_iff₀ (sq_pos_of_pos hu0)).mpr
  calc
    _ ≤ Real.exp (9*Real.log t/10) * (minimumCoefficient * Real.exp (Real.log t/10)) :=
      mul_le_mul_of_nonneg_left (polynomial_exponential_gap hu) (Real.exp_pos _).le
    _ = minimumCoefficient * t := by
      rw [show Real.exp (9*Real.log t/10) * (minimumCoefficient * Real.exp (Real.log t/10)) =
        minimumCoefficient * (Real.exp (9*Real.log t/10) * Real.exp (Real.log t/10)) by ring,
        ← Real.exp_add, show 9*Real.log t/10 + Real.log t/10 = Real.log t by ring,
        Real.exp_log ht]

theorem bin_failure_bound {t : ℝ} (ht : 0 < t) (hu : 740 ≤ Real.log t) :
    4 * t ^ (11/5 : ℝ) * Real.exp (-minimumCoefficient*t/(Real.log t)^2) < 1 := by
  let u := Real.log t
  let E := minimumCoefficient*t/u^2
  have hGrowth : Real.exp (9*u/10) ≤ E := bin_exponent_growth ht hu
  have hLinear : 2 + 11*u/5 < Real.exp (9*u/10) := by
    have he := Real.pow_div_factorial_le_exp (9*u/10) (by dsimp [u]; linarith) 2
    norm_num [Nat.factorial] at he
    have hpow : 740*u ≤ u^2 := by dsimp [u] at *; nlinarith
    dsimp [u] at *
    nlinarith
  have hFour : (4 : ℝ) ≤ Real.exp 2 := by
    have he := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 2) 3
    norm_num [Finset.sum_range_succ, Nat.factorial] at he
    linarith
  have hPref : 4*t^(11/5 : ℝ) < Real.exp E := by
    calc
      _ ≤ Real.exp 2 * Real.exp (11*u/5) := by
        have hp : t^(11/5 : ℝ) = Real.exp (11*u/5) := by
          rw [Real.rpow_def_of_pos ht]
          congr 1
          dsimp [u]
          ring
        rw [hp]
        exact mul_le_mul_of_nonneg_right hFour (Real.exp_pos _).le
      _ = Real.exp (2+11*u/5) := (Real.exp_add _ _).symm
      _ < Real.exp E := Real.exp_lt_exp.mpr (hLinear.trans_le hGrowth)
  calc
    _ = (4*t^(11/5 : ℝ))*Real.exp (-E) := by congr 2; dsimp [E, u]; ring
    _ < Real.exp E * Real.exp (-E) := mul_lt_mul_of_pos_right hPref (Real.exp_pos _)
    _ = 1 := by rw [← Real.exp_add]; simp

theorem bin_failure_coefficient_bound {t : ℝ} (ht : 0 < t) (hu : 740 ≤ Real.log t) :
    4*t^(11/5 : ℝ)*Real.exp (-binConcentrationCoefficient*t/(Real.log t)^2) < 1 := by
  have hC : minimumCoefficient ≤ binConcentrationCoefficient := bin_concentration_coefficient_bound.le
  have hExp : Real.exp (-binConcentrationCoefficient*t/(Real.log t)^2) ≤
      Real.exp (-minimumCoefficient*t/(Real.log t)^2) := by
    apply Real.exp_le_exp.mpr
    apply div_le_div_of_nonneg_right _ (sq_nonneg _)
    nlinarith
  exact (mul_le_mul_of_nonneg_left hExp (by positivity)).trans_lt (bin_failure_bound ht hu)

/-- The exact coefficient certified in Appendix A.1 gives the source
failure sum, for any batch count at most2t and order at most t^(6/5). -/
theorem actual_bin_failure_bound {t n : ℝ} (ht : 0 < t) (hu : 740 ≤ Real.log t)
    {batches : ℕ} (hB : (batches : ℝ) ≤ 2*t) (hn0 : 0 ≤ n)
    (hn : n ≤ t^(6/5 : ℝ)) :
    2*(batches : ℝ)*n*Real.exp (-binConcentrationCoefficient*t/(Real.log t)^2) < 1 := by
  have hC : minimumCoefficient ≤ binConcentrationCoefficient := bin_concentration_coefficient_bound.le
  have hpref : 2*(batches : ℝ)*n ≤ 4*t^(11/5 : ℝ) := by
    calc
      _ ≤ 2*(2*t)*t^(6/5 : ℝ) := by gcongr
      _ = _ := by
        rw [show 2*(2*t)*t^(6/5 : ℝ) = 4*(t^(1 : ℝ)*t^(6/5 : ℝ)) by rw [Real.rpow_one]; ring,
          ← Real.rpow_add ht]
        norm_num
  have hExp : Real.exp (-binConcentrationCoefficient*t/(Real.log t)^2) ≤
      Real.exp (-minimumCoefficient*t/(Real.log t)^2) := by
    apply Real.exp_le_exp.mpr
    apply div_le_div_of_nonneg_right _ (sq_nonneg _)
    nlinarith
  exact (mul_le_mul hpref hExp (Real.exp_pos _).le (by positivity)).trans_lt (bin_failure_bound ht hu)

end
end HadwigerConstant.Arithmetic.SmallGraphBinFailure
