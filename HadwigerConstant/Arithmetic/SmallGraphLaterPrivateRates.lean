import HadwigerConstant.Arithmetic.SmallGraphPrivateRates
import HadwigerConstant.Probability.RetentionExponential

/-! # Exact later-column exponential retention and survival certificates -/

namespace HadwigerConstant.Arithmetic.SmallGraphPrivateRates
open SmallGraphCoefficient SmallGraphConcentration SmallGraphStageParameters SmallGraphLocalRates
open Probability
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 5000000
set_option maxRecDepth 8192

def laterProbabilityUpper : ℝ := 105358262 / 10 ^ 12
def laterIntensityUpper : ℝ := 1029 * laterProbabilityUpper
def laterExponentUpper : ℝ := 1029 * laterProbabilityUpper / (1 - rhoTwo ^ 2 * laterProbabilityUpper)

/-- The exact later-stage exponential allocation estimate, certified
by a positive Taylor lower bound for exp at the rational upper intensity. -/
theorem later_retention_bound : zetaLater < limitingRetention (1029 * survivalLater) := by
  have hz : 0 < laterIntensityUpper := by norm_num [laterIntensityUpper, laterProbabilityUpper]
  have hs := Real.sum_le_exp_of_nonneg hz.le 12
  have hnum : 1 / (1 - zetaLater * laterIntensityUpper) <
      ∑ i ∈ Finset.range 12, laterIntensityUpper ^ i / (Nat.factorial i : ℝ) := by
    norm_num [zetaLater, laterIntensityUpper, laterProbabilityUpper, Finset.sum_range_succ, Nat.factorial]
  have hinv := one_div_lt_one_div_of_lt
    (by norm_num [zetaLater, laterIntensityUpper, laterProbabilityUpper] :
      (0 : ℝ) < 1 / (1 - zetaLater * laterIntensityUpper)) (hnum.trans_le hs)
  have hexp : Real.exp (-laterIntensityUpper) < 1 - zetaLater * laterIntensityUpper := by
    simpa only [Real.exp_neg, one_div, inv_inv] using hinv
  have hratio : zetaLater < limitingRetention laterIntensityUpper := by
    apply (lt_div_iff₀ hz).mpr
    linarith
  have hactual : 0 < 1029 * survivalLater := by unfold survivalLater; positivity
  have hle : 1029 * survivalLater ≤ laterIntensityUpper :=
    mul_le_mul_of_nonneg_left survivalLater_le (by norm_num)
  exact hratio.trans_le (limitingRetention_antitoneOn hactual hz hle)

/-- The exact later-stage complement-survival estimate. A rational
upper bound on its exponent is fed to a proved Taylor upper bound. -/
theorem later_survival_bound : etaLater + deviation <
    Real.exp (-(1029 * survivalLater / (1 - rhoTwo ^ 2 * survivalLater))) := by
  have hp : survivalLater ≤ laterProbabilityUpper := survivalLater_le
  have hmul := mul_le_mul_of_nonneg_left hp (sq_nonneg rhoTwo)
  have hdenUpper : 0 < 1 - rhoTwo ^ 2 * laterProbabilityUpper := by
    norm_num [rhoTwo, laterProbabilityUpper]
  have hden : 0 < 1 - rhoTwo ^ 2 * survivalLater := by linarith
  have hExp : 1029 * survivalLater / (1 - rhoTwo ^ 2 * survivalLater) ≤ laterExponentUpper := by
    apply (div_le_div_iff₀ hden hdenUpper).mpr
    nlinarith only [hp]
  have hA0 : 0 ≤ laterExponentUpper := by norm_num [laterExponentUpper, laterProbabilityUpper, rhoTwo]
  have hA1 : laterExponentUpper ≤ 1 := by norm_num [laterExponentUpper, laterProbabilityUpper, rhoTwo]
  have hs := Real.exp_bound' hA0 hA1 (n := 12) (by norm_num)
  have hnum : (∑ i ∈ Finset.range 12, laterExponentUpper ^ i / (Nat.factorial i : ℝ)) +
      laterExponentUpper ^ 12 * (12 + 1) / ((Nat.factorial 12 : ℝ) * 12) <
      1 / (etaLater + deviation) := by
    norm_num [laterExponentUpper, laterProbabilityUpper, rhoTwo, etaLater, deviation,
      Finset.sum_range_succ, Nat.factorial]
  have hinv := one_div_lt_one_div_of_lt (Real.exp_pos laterExponentUpper) (hs.trans_lt hnum)
  have hbase : etaLater + deviation < Real.exp (-laterExponentUpper) := by
    simpa only [Real.exp_neg, one_div, inv_inv] using hinv
  exact hbase.trans_le (Real.exp_le_exp.mpr (neg_le_neg hExp))

end
end HadwigerConstant.Arithmetic.SmallGraphPrivateRates
