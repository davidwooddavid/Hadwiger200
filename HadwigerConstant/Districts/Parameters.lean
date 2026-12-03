import HadwigerConstant.Districts.ConsequencesDensity

/-! # Full all-range extraction parameters, manuscript dist:parameters8.3 -/

set_option autoImplicit false
namespace HadwigerConstant.Districts
open Arithmetic.DistrictParameters
open scoped Classical

/-- The positive integer beta in the two displayed parameter pairs. -/
def parameterBetaNat (district : Bool) : ℕ := if district then 26 else 15

lemma parameterBetaNat_cast (district : Bool) : (parameterBetaNat district : ℝ) = parameterBeta district := by
  cases district <;> norm_num [parameterBetaNat, parameterBeta]

/-- The literal integer-t version of every hypothesis of8.2 and its
strict order comparison, for both exact pairs of8.3. -/
theorem parameters (t : ℕ) (hlarge : Real.exp 740 ≤ (t : ℝ)) (district : Bool) :
    2 < parameterA district ∧ 0 < parameterBetaNat district ∧
      0 < extractionEta district ∧
      parameterA district * 6400 * Real.sqrt (2 * parameterBeta district / (10 : ℝ) ^ 16) +
          2 * parameterA district * parameterBeta district / ((10 : ℝ) ^ 16 * Real.log t) ≤
        extractionEta district / 2 ∧
      60 * parameterBeta district / ((10 : ℝ) ^ 16 * Real.sqrt (Real.log t)) < extractionEta district / 2 ∧
      (10 : ℝ) ^ 16 * Real.log t < parameterA district * (parameterA district - 1) * t ∧
      (10 : ℝ) ^ 16 * t * Real.log t < (t : ℝ) ^ (53 / 50 : ℝ) := by
  obtain ⟨ht, hlog⟩ := large_t_domain hlarge
  have htR : (0 : ℝ) < t := by exact_mod_cast (show 0 < t by omega)
  obtain ⟨heta, herror, hempty, hweight⟩ := extraction_hypotheses district hlog
  have hweight' : (10 : ℝ) ^ 16 * Real.log t < parameterA district * (parameterA district - 1) * t := by
    simpa only [Real.exp_log htR] using hweight
  refine ⟨(parameter_domains district).1, ?_, heta, herror, hempty, hweight', district_order_bound t hlarge⟩
  cases district <;> norm_num [parameterBetaNat]

end HadwigerConstant.Districts
