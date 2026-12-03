import HadwigerConstant.Arithmetic.EntryMargins

/-!
# The exact small-graph coefficient and bin slack

This module verifies the numerical quantities `S`, `D_bin` and the bin
concentration coefficient in paper `sg:bin-count`, `sg:bin-gap` and Appendix A.1.
No allocation, survival or concentration theorem is inferred from these
numerical certificates alone.
-/

namespace HadwigerConstant.Arithmetic.SmallGraphCoefficient

open scoped BigOperators

noncomputable section

set_option maxHeartbeats 8000000

def rhoOne : ℝ := 34356 / 100000
def rhoTwo : ℝ := 21983 / 500000
def stageZeroCoefficient : ℝ := 7024259 / 1000000
def stageOneCoefficient : ℝ := 11027830 / 1000000
def laterStageCoefficient : ℝ := 9158144 / 1000000
def smallGraphL : ℝ := 18627 / 1000
def binDenominator : ℝ := 18626677

/-- The exact infinite-stage coefficient after the geometric sums are evaluated. -/
def smallGraphSeries : ℝ :=
  2 * stageZeroCoefficient + rhoOne * stageOneCoefficient +
    rhoTwo * ((9 / 8 : ℝ) * (laterStageCoefficient + 2 * Real.log (1 / rhoTwo)) +
      18 * Real.log 9 / 64)

set_option maxRecDepth 8192 in
/-- A thirty-term exact Taylor certificate for the logarithm in the tail coefficient. -/
theorem log_inverse_rho_bound :
    Real.log (1 / rhoTwo) < (3124338671045 : ℝ) / 10 ^ 12 := by
  apply (Real.log_lt_iff_lt_exp (by norm_num [rhoTwo] : 0 < 1 / rhoTwo)).mpr
  have hs := Real.sum_le_exp_of_nonneg
    (show (0 : ℝ) ≤ 3124338671045 / 10 ^ 12 by norm_num) 30
  have hc : 1 / rhoTwo <
      ∑ i ∈ Finset.range 30,
        ((3124338671045 : ℝ) / 10 ^ 12) ^ i / (Nat.factorial i : ℝ) := by
    norm_num [rhoTwo, Finset.sum_range_succ, Nat.factorial]
  exact lt_of_lt_of_le hc hs

set_option maxRecDepth 8192 in
/-- A thirty-term exact Taylor certificate for `log 9`. -/
theorem log_nine_bound : Real.log (9 : ℝ) < (2197224577337 : ℝ) / 10 ^ 12 := by
  apply (Real.log_lt_iff_lt_exp (by norm_num : (0 : ℝ) < 9)).mpr
  have hs := Real.sum_le_exp_of_nonneg
    (show (0 : ℝ) ≤ 2197224577337 / 10 ^ 12 by norm_num) 30
  have hc : (9 : ℝ) <
      ∑ i ∈ Finset.range 30,
        ((2197224577337 : ℝ) / 10 ^ 12) ^ i / (Nat.factorial i : ℝ) := by
    norm_num [Finset.sum_range_succ, Nat.factorial]
  exact lt_of_lt_of_le hc hs

/-- The small-graph sum is strictly below the exact decimal recorded in Appendix A.1. -/
theorem small_graph_series_bound : smallGraphSeries < (18626458 : ℝ) / 10 ^ 6 := by
  have h₁ := log_inverse_rho_bound
  have h₂ := log_nine_bound
  norm_num [rhoTwo] at h₁
  unfold smallGraphSeries
  norm_num [rhoOne, rhoTwo, stageZeroCoefficient, stageOneCoefficient,
    laterStageCoefficient] at ⊢
  nlinarith

/-- The stronger bin-count inequality uses the full logarithmic certificates. -/
theorem bin_count_bound :
    (10 : ℝ) ^ 6 * (1 + 1 / (10 : ℝ) ^ 6) * smallGraphSeries + 201 <
      (18626676890 : ℝ) / 1000 ∧
      (18626676890 : ℝ) / 1000 < binDenominator := by
  constructor
  · have h₁ := log_inverse_rho_bound
    have h₂ := log_nine_bound
    norm_num [rhoTwo] at h₁
    unfold smallGraphSeries
    norm_num [rhoOne, rhoTwo, stageZeroCoefficient, stageOneCoefficient,
      laterStageCoefficient] at ⊢
    nlinarith
  · norm_num [binDenominator]

/-- The exact survival gap used in paper `sg:bin-gap`. -/
def binGap : ℝ := 1 - 1 / (10 : ℝ) ^ 6 - Real.exp (-smallGraphL / binDenominator)

/-- A three-term positive Taylor bound certifies the tiny but strictly positive bin gap. -/
theorem bin_gap_bound : (168407 : ℝ) / 10 ^ 16 < binGap := by
  let x : ℝ := smallGraphL / binDenominator
  have hx : 0 ≤ x := by norm_num [x, smallGraphL, binDenominator]
  have hs := Real.sum_le_exp_of_nonneg hx 3
  have hs' : 1 + x + x ^ 2 / 2 ≤ Real.exp x := by
    simpa [Finset.sum_range_succ, Nat.factorial] using hs
  have hp : 0 < 1 + x + x ^ 2 / 2 := by positivity
  have hr : 1 / Real.exp x ≤ 1 / (1 + x + x ^ 2 / 2) :=
    one_div_le_one_div_of_le hp hs'
  have hc : (168407 : ℝ) / 10 ^ 16 <
      1 - 1 / (10 : ℝ) ^ 6 - 1 / (1 + x + x ^ 2 / 2) := by
    norm_num [x, smallGraphL, binDenominator]
  have he : Real.exp (-smallGraphL / binDenominator) = 1 / Real.exp x := by
    rw [show -smallGraphL / binDenominator = -x by dsimp [x]; ring, Real.exp_neg]
    simp only [one_div]
  unfold binGap
  rw [he]
  linarith

/-- The concentration coefficient whose lower bound is recorded in Appendix A.1. -/
def binConcentrationCoefficient : ℝ :=
  binGap ^ 2 * ((10 : ℝ) ^ 6 * (1 + 1 / (10 : ℝ) ^ 6) * laterStageCoefficient) ^ 2 /
    (2 * (10 : ℝ) ^ 8 * (smallGraphL + 1))

/-- The numerical coefficient in the bin concentration exponent exceeds `6*10^-18`. -/
theorem bin_concentration_coefficient_bound :
    6 / (10 : ℝ) ^ 18 < binConcentrationCoefficient := by
  have hg := bin_gap_bound
  have hs := pow_le_pow_left₀
    (by norm_num : (0 : ℝ) ≤ 168407 / 10 ^ 16) hg.le 2
  unfold binConcentrationCoefficient
  norm_num [laterStageCoefficient, smallGraphL] at hs ⊢
  nlinarith

assert_no_sorry bin_count_bound
assert_no_sorry bin_gap_bound
assert_no_sorry bin_concentration_coefficient_bound
#print axioms bin_count_bound
#print axioms bin_gap_bound
#print axioms bin_concentration_coefficient_bound

end
end HadwigerConstant.Arithmetic.SmallGraphCoefficient
