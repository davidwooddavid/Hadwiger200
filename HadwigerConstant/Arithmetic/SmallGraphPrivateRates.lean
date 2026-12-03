import HadwigerConstant.Arithmetic.SmallGraphLocalRates
import HadwigerConstant.Probability.RetentionAverage

/-! # Exact private-allocation and complement rates -/

namespace HadwigerConstant.Arithmetic.SmallGraphPrivateRates
open SmallGraphCoefficient SmallGraphConcentration SmallGraphStageParameters SmallGraphLocalRates
open Probability
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 5000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 10000

def etaZero : ℝ := 88831710 / 100000000
def etaOne : ℝ := 89291339 / 100000000
def etaLater : ℝ := 89725614 / 100000000
def zetaZero : ℝ := 94347665 / 100000000
def zetaOne : ℝ := 94545392 / 100000000
def zetaLater : ℝ := 94770013 / 100000000

def stageEta (j : ℕ) : ℝ := if j = 0 then etaZero else if j = 1 then etaOne else etaLater
def stageZeta (j : ℕ) : ℝ := if j = 0 then zetaZero else if j = 1 then zetaOne else zetaLater
def stageMu (j : ℕ) : ℝ := if j = 0 then 12 / 266 else if j = 1 then 84 / (6973 * rhoOne)
  else 1 / (729 * rhoTwo)

theorem initial_survival_zero : etaZero + deviation < (1 - survivalZero) ^ 133 := by
  have hnum : etaZero + deviation < (1 - (890026786 : ℝ) / 10 ^ 12) ^ 133 := by
    norm_num [etaZero, deviation]
  exact hnum.trans_le (pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1 - 890026786 / 10 ^ 12)
    (by linarith only [survivalZero_le]) _)

theorem initial_retention_zero : zetaZero < retentionAverage 133 survivalZero := by
  have hnum : zetaZero < (1 - (1 - (890026786 : ℝ) / 10 ^ 12) ^ 133) /
      (133 * (890026786 / 10 ^ 12)) := by norm_num [zetaZero]
  have hAvg := retentionAverage_antitone (q := 133)
    (show 0 ≤ survivalZero from (Real.exp_pos _).le) survivalZero_le (by norm_num)
  rw [retentionAverage_formula 133 (by norm_num) _ (by norm_num)] at hAvg
  exact hnum.trans_le hAvg

theorem initial_survival_one : etaOne + deviation < (1 - survivalOne) ^ 6973 := by
  have hnum : etaOne + deviation < (1 - (16243301 : ℝ) / 10 ^ 12) ^ 6973 := by
    norm_num [etaOne, deviation]
  exact hnum.trans_le (pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1 - 16243301 / 10 ^ 12)
    (by linarith only [survivalOne_le]) _)

theorem initial_retention_one : zetaOne < retentionAverage 6973 survivalOne := by
  have hnum : zetaOne < (1 - (1 - (16243301 : ℝ) / 10 ^ 12) ^ 6973) /
      (6973 * (16243301 / 10 ^ 12)) := by norm_num [zetaOne]
  have hAvg := retentionAverage_antitone (q := 6973)
    (show 0 ≤ survivalOne from (Real.exp_pos _).le) survivalOne_le (by norm_num)
  rw [retentionAverage_formula 6973 (by norm_num) _ (by norm_num)] at hAvg
  exact hnum.trans_le hAvg

/-- The exact three margins after the retained fractional weight is
converted to private clique-minor order. All entries are rational. -/
theorem private_fractional_margin (j : ℕ) :
    stageMu j + 3 * deviation < (stageZeta j * (stageXi j - deviation) - deviation) / 2 := by
  rcases j with _ | _ | j
  · norm_num [stageMu, stageZeta, stageXi, zetaZero, xiZero, deviation]
  · norm_num [stageMu, stageZeta, stageXi, zetaOne, xiOne, rhoOne, deviation]
  · norm_num [stageMu, stageZeta, stageXi, zetaLater, xiLater, rhoTwo, deviation]

end
end HadwigerConstant.Arithmetic.SmallGraphPrivateRates
