import HadwigerConstant.Arithmetic.SmallGraphStageParameters

/-!
# The actual local-rate parameters for small-graph localisation

This verifies the three local-rate inequalities in `sg:local-rates`, together
with the actual stage connectivity ceiling and its survival loss. All decimal
entries are exact rational values. Positive Taylor certificates bound the
three exponential survival constants.
-/

namespace HadwigerConstant.Arithmetic.SmallGraphLocalRates

open SmallGraphCoefficient SmallGraphConcentration SmallGraphStageParameters
open scoped BigOperators

noncomputable section

set_option maxHeartbeats 5000000
set_option maxRecDepth 8192

def degreeZero : ℝ := 8555505 / 100000
def degreeOne : ℝ := 56892417 / 100000
def degreeLater : ℝ := 21481821 / 100000

def xiZero : ℝ := 9563255 / 100000000
def xiOne : ℝ := 7417432 / 100000000
def xiLater : ℝ := 6584477 / 100000000

def survivalZero : ℝ := Real.exp (-stageZeroCoefficient)
def survivalOne : ℝ := Real.exp (-stageOneCoefficient)
def survivalLater : ℝ := Real.exp (-laterStageCoefficient)

def thetaZero : ℝ := (degreeZero + deviation) * survivalZero / 2
def thetaOne : ℝ := (degreeOne + deviation) * survivalOne / rhoOne
def thetaLater : ℝ := (degreeLater + deviation) * survivalLater

def tauZero : ℝ := rhoOne / 2
def tauOne : ℝ := rhoTwo / rhoOne
def tauLater : ℝ := 1 / 9

/-- The actual stage connectivity parameter `k` preceding `sg:concentration`. -/
def stageK (j : ℕ) (t : ℝ) : ℕ :=
  if j = 0 then Nat.ceil (degreeZero * t) else if j = 1 then Nat.ceil (degreeOne * t)
  else Nat.ceil (degreeLater * t * stageY j t)

def stageTheta (j : ℕ) : ℝ := if j = 0 then thetaZero else if j = 1 then thetaOne else thetaLater
def stageXi (j : ℕ) : ℝ := if j = 0 then xiZero else if j = 1 then xiOne else xiLater
def stageTau (j : ℕ) : ℝ := if j = 0 then tauZero else if j = 1 then tauOne else tauLater

/-- The actual common single-vertex survival bound `p` in `sg:survival`. -/
def stageSurvivalBound (j : ℕ) (t : ℝ) : ℝ :=
  Real.exp (-(stageN j t : ℝ) / (1000001 * stageR j t))

/-- A Taylor upper bound on the first exact exponential parameter. -/
theorem survivalZero_le : survivalZero ≤ (890026786 : ℝ) / 10 ^ 12 := by
  have hs := Real.sum_le_exp_of_nonneg
    (by norm_num [stageZeroCoefficient] : 0 ≤ stageZeroCoefficient) 40
  have hp : 1 / ((890026786 : ℝ) / 10 ^ 12) <
      ∑ i ∈ Finset.range 40, stageZeroCoefficient ^ i / (Nat.factorial i : ℝ) := by
    norm_num [stageZeroCoefficient, Finset.sum_range_succ, Nat.factorial]
  have h := one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 1 / (890026786 / 10 ^ 12))
    (hp.le.trans hs)
  simpa only [survivalZero, Real.exp_neg, one_div_one_div, one_div, inv_inv] using h

/-- A Taylor upper bound on the second exact exponential parameter. -/
theorem survivalOne_le : survivalOne ≤ (16243301 : ℝ) / 10 ^ 12 := by
  have hs := Real.sum_le_exp_of_nonneg
    (by norm_num [stageOneCoefficient] : 0 ≤ stageOneCoefficient) 40
  have hp : 1 / ((16243301 : ℝ) / 10 ^ 12) <
      ∑ i ∈ Finset.range 40, stageOneCoefficient ^ i / (Nat.factorial i : ℝ) := by
    norm_num [stageOneCoefficient, Finset.sum_range_succ, Nat.factorial]
  have h := one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 1 / (16243301 / 10 ^ 12))
    (hp.le.trans hs)
  simpa only [survivalOne, Real.exp_neg, one_div_one_div, one_div, inv_inv] using h

/-- A Taylor upper bound on the common later-stage exponential parameter. -/
theorem survivalLater_le : survivalLater ≤ (105358262 : ℝ) / 10 ^ 12 := by
  have hs := Real.sum_le_exp_of_nonneg
    (by norm_num [laterStageCoefficient] : 0 ≤ laterStageCoefficient) 40
  have hp : 1 / ((105358262 : ℝ) / 10 ^ 12) <
      ∑ i ∈ Finset.range 40, laterStageCoefficient ^ i / (Nat.factorial i : ℝ) := by
    norm_num [laterStageCoefficient, Finset.sum_range_succ, Nat.factorial]
  have h := one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 1 / (105358262 / 10 ^ 12))
    (hp.le.trans hs)
  simpa only [survivalLater, Real.exp_neg, one_div_one_div, one_div, inv_inv] using h

/-- All three actual inequalities in `sg:local-rates`, in every stage. -/
theorem stage_local_rates (j : ℕ) :
    stageTheta j < stageXi j ∧
    (49 / 16 : ℝ) * (stageTheta j + deviation) < stageTau j ∧
    stageXi j + 4 * deviation < stageTau j - 2 * stageTheta j := by
  unfold stageTheta stageXi stageTau
  split_ifs
  · have hp := survivalZero_le
    norm_num [thetaZero, degreeZero, deviation, xiZero, tauZero, rhoOne] at ⊢
    constructor
    · nlinarith
    constructor <;> nlinarith
  · have hp := survivalOne_le
    norm_num [thetaOne, degreeOne, deviation, xiOne, tauOne, rhoOne, rhoTwo] at ⊢
    constructor
    · nlinarith
    constructor <;> nlinarith
  · have hp := survivalLater_le
    norm_num [thetaLater, degreeLater, deviation, xiLater, tauLater] at ⊢
    constructor
    · nlinarith
    constructor <;> nlinarith

end

end HadwigerConstant.Arithmetic.SmallGraphLocalRates
