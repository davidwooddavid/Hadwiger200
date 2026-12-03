import HadwigerConstant.Arithmetic.HistoryEstimates
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# The all-range district and junction parameter checks

This module verifies the analytic hypotheses of paper `dist:extraction`
for the two pairs in `dist:parameters`, over the whole domain `u=log t≥740`.
The existence and structural properties of extracted graphs remain separate.
-/

namespace HadwigerConstant.Arithmetic.DistrictParameters

open HadwigerConstant.Arithmetic.HistoryEstimates
open scoped BigOperators

noncomputable section

set_option maxHeartbeats 4000000

/-- `true` is the district pair, and `false` is the junction pair. -/
def parameterA (district : Bool) : ℝ := if district then 231 / 10 else 251 / 20

def parameterBeta (district : Bool) : ℝ := if district then 26 else 15

def extractionEta (district : Bool) : ℝ :=
  parameterBeta district * (1 - 2 / parameterA district) - parameterA district

def firstErrorBound (district : Bool) : ℝ :=
  if district then 1067 / 100000 else 44 / 10000

/-- The paper's exact positive slack values for the two parameter pairs. -/
theorem eta_values :
    extractionEta true = 1499 / 2310 ∧ extractionEta false = 299 / 5020 := by
  norm_num [extractionEta, parameterA, parameterBeta]

/-- Both pairs have the required domains and positive extraction slack. -/
theorem parameter_domains (district : Bool) :
    2 < parameterA district ∧ 0 < parameterBeta district ∧
      0 < extractionEta district := by
  cases district <;> norm_num [parameterA, parameterBeta, extractionEta]

/-- Exact square-root certificates for the first extraction-error term. -/
theorem first_error (district : Bool) :
    parameterA district * 6400 *
      Real.sqrt (2 * parameterBeta district / (10 : ℝ) ^ 16) <
        firstErrorBound district := by
  have hrad : 0 ≤ 2 * parameterBeta district / (10 : ℝ) ^ 16 := by
    cases district <;> norm_num [parameterBeta]
  have hs := Real.sq_sqrt hrad
  have hn := Real.sqrt_nonneg (2 * parameterBeta district / (10 : ℝ) ^ 16)
  cases district <;>
    norm_num [parameterA, parameterBeta, firstErrorBound] at hs hn ⊢ <;>
    nlinarith

/-- The second extraction-error term is bounded for every `u≥740`. -/
theorem second_error (district : Bool) {u : ℝ} (hu : 740 ≤ u) :
    2 * parameterA district * parameterBeta district / ((10 : ℝ) ^ 16 * u) <
      2 / (10 : ℝ) ^ 16 := by
  have hup : 0 < u := by linarith
  apply (div_lt_iff₀ (by positivity : 0 < (10 : ℝ) ^ 16 * u)).mpr
  cases district <;> norm_num [parameterA, parameterBeta] <;> linarith

/-- Paper `dist:error` holds throughout the required range, with strict slack. -/
theorem extraction_error (district : Bool) {u : ℝ} (hu : 740 ≤ u) :
    parameterA district * 6400 * Real.sqrt (2 * parameterBeta district / (10 : ℝ) ^ 16) +
      2 * parameterA district * parameterBeta district / ((10 : ℝ) ^ 16 * u) <
        extractionEta district / 2 := by
  have h₁ := first_error district
  have h₂ := second_error district hu
  have hm : firstErrorBound district + 2 / (10 : ℝ) ^ 16 < extractionEta district / 2 := by
    cases district <;> norm_num [firstErrorBound, extractionEta, parameterA, parameterBeta]
  linarith

/-- The empty-original-set contradiction is valid throughout `u≥740`. -/
theorem empty_error (district : Bool) {u : ℝ} (hu : 740 ≤ u) :
    60 * parameterBeta district / ((10 : ℝ) ^ 16 * Real.sqrt u) <
      extractionEta district / 2 := by
  have hu₀ : 0 ≤ u := by linarith
  have hs := Real.sq_sqrt hu₀
  have hn := Real.sqrt_nonneg u
  have h27 : (27 : ℝ) < Real.sqrt u := by nlinarith
  have hbound : 60 * parameterBeta district / ((10 : ℝ) ^ 16 * Real.sqrt u) <
      6 / (10 : ℝ) ^ 15 := by
    apply (div_lt_iff₀ (by positivity : 0 < (10 : ℝ) ^ 16 * Real.sqrt u)).mpr
    cases district <;> norm_num [parameterBeta] <;> linarith
  have hm : 6 / (10 : ℝ) ^ 15 < extractionEta district / 2 := by
    cases district <;> norm_num [extractionEta, parameterA, parameterBeta]
  exact lt_trans hbound hm

/-- Paper `dist:weight` holds for every `t=exp u`, `u≥740`. -/
theorem extraction_weight (district : Bool) {u : ℝ} (hu : 740 ≤ u) :
    (10 : ℝ) ^ 16 * u <
      parameterA district * (parameterA district - 1) * Real.exp u := by
  have hup : 0 < u := by linarith
  have he := Real.pow_div_factorial_le_exp u hup.le 8
  norm_num [Nat.factorial] at he
  have hu₇ := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 740) hu 7
  have hmul := mul_le_mul_of_nonneg_right hu₇ hup.le
  have hc₀ : 0 ≤ parameterA district * (parameterA district - 1) / 40320 := by
    cases district <;> norm_num [parameterA]
  have hc : (10 : ℝ) ^ 16 <
      parameterA district * (parameterA district - 1) * ((740 : ℝ) ^ 7 / 40320) := by
    cases district <;> norm_num [parameterA]
  calc
    (10 : ℝ) ^ 16 * u <
        (parameterA district * (parameterA district - 1) * ((740 : ℝ) ^ 7 / 40320)) * u :=
      mul_lt_mul_of_pos_right hc hup
    _ = (parameterA district * (parameterA district - 1) / 40320) * ((740 : ℝ) ^ 7 * u) := by
      ring
    _ ≤ (parameterA district * (parameterA district - 1) / 40320) * (u ^ 7 * u) :=
      mul_le_mul_of_nonneg_left hmul hc₀
    _ = parameterA district * (parameterA district - 1) * (u ^ 8 / 40320) := by ring
    _ ≤ parameterA district * (parameterA district - 1) * Real.exp u :=
      mul_le_mul_of_nonneg_left he (by cases district <;> norm_num [parameterA])

set_option maxRecDepth 8192 in
/-- Exact Taylor bound used for the district order estimate. -/
theorem exp_four_point_four_four : (80 : ℝ) < Real.exp (111 / 25 : ℝ) := by
  have hs := Real.sum_le_exp_of_nonneg (show (0 : ℝ) ≤ 111 / 25 by norm_num) 20
  have hc : (80 : ℝ) <
      ∑ i ∈ Finset.range 20, (111 / 25 : ℝ) ^ i / (Nat.factorial i : ℝ) := by
    norm_num [Finset.sum_range_succ, Nat.factorial]
  exact lt_of_lt_of_le hc hs

/-- The district order bound at the threshold is a strict exact inequality. -/
theorem district_order_endpoint : (10 : ℝ) ^ 16 * 740 < Real.exp (222 / 5 : ℝ) := by
  have hp := pow_lt_pow_left₀ exp_four_point_four_four
    (by norm_num : (0 : ℝ) ≤ 80) (by norm_num : (10 : ℕ) ≠ 0)
  have he := Real.exp_nat_mul (111 / 25 : ℝ) 10
  norm_num at he
  rw [← he] at hp
  norm_num at hp ⊢
  linarith

/-- The district order estimate holds throughout the domain, not only at `u=740`. -/
theorem district_order_all_range {u : ℝ} (hu : 740 ≤ u) :
    (10 : ℝ) ^ 16 * u < Real.exp ((3 / 50 : ℝ) * u) := by
  have hm := pow_mul_exp_neg_antitone (n := 1) (α := (3 / 50 : ℝ))
    (by norm_num : (0 : ℝ) < 740) hu (by norm_num)
  have hb : (10 : ℝ) ^ 16 * 740 * Real.exp (-(222 / 5 : ℝ)) < 1 := by
    rw [Real.exp_neg]
    exact (div_lt_one (Real.exp_pos _)).mpr district_order_endpoint
  have hm' := mul_le_mul_of_nonneg_left hm (by norm_num : (0 : ℝ) ≤ 10 ^ 16)
  norm_num at hm'
  have hsmall : (10 : ℝ) ^ 16 * u * Real.exp (-((3 / 50 : ℝ) * u)) < 1 := by
    norm_num [mul_assoc] at hm' ⊢
    linarith
  rw [Real.exp_neg] at hsmall
  exact (div_lt_one (Real.exp_pos _)).mp hsmall

/-- Both pairs satisfy all four analytic hypotheses of paper `dist:extraction`. -/
theorem extraction_hypotheses (district : Bool) {u : ℝ} (hu : 740 ≤ u) :
    0 < extractionEta district ∧
      parameterA district * 6400 * Real.sqrt (2 * parameterBeta district / (10 : ℝ) ^ 16) +
          2 * parameterA district * parameterBeta district / ((10 : ℝ) ^ 16 * u) ≤
        extractionEta district / 2 ∧
      60 * parameterBeta district / ((10 : ℝ) ^ 16 * Real.sqrt u) < extractionEta district / 2 ∧
      (10 : ℝ) ^ 16 * u < parameterA district * (parameterA district - 1) * Real.exp u := by
  exact ⟨(parameter_domains district).2.2, (extraction_error district hu).le,
    empty_error district hu, extraction_weight district hu⟩

/-- The district order comparison in the paper's actual real-power notation. -/
theorem district_order_rpow {u : ℝ} (hu : 740 ≤ u) :
    (10 : ℝ) ^ 16 * Real.exp u * u < (Real.exp u) ^ (53 / 50 : ℝ) := by
  rw [Real.rpow_def_of_pos (Real.exp_pos u), Real.log_exp]
  have h := mul_lt_mul_of_pos_left (district_order_all_range hu) (Real.exp_pos u)
  have he : Real.exp u * Real.exp ((3 / 50 : ℝ) * u) = Real.exp (u * (53 / 50 : ℝ)) := by
    rw [← Real.exp_add]
    congr 1
    ring
  rw [he] at h
  simpa only [mul_assoc, mul_comm, mul_left_comm] using h

/-- The homogeneous density function used in paper `dist:mader`. -/
def retainedDensity (μ k : ℝ) : ℝ := (μ + Real.sqrt (μ ^ 2 - 2 * μ * k)) / 2

/-- The two retained-density inequalities in Appendix A.1. -/
theorem retained_density_bounds :
    retainedDensity (577 / 50) (201 / 100) > (10427 : ℝ) / 1000 ∧
      retainedDensity (627 / 100) 2 > (5021 : ℝ) / 1000 := by
  constructor
  · have hs := Real.sq_sqrt (show (0 : ℝ) ≤ (577 / 50) ^ 2 - 2 * (577 / 50) * (201 / 100) by norm_num)
    have hn := Real.sqrt_nonneg ((577 / 50 : ℝ) ^ 2 - 2 * (577 / 50) * (201 / 100))
    norm_num [retainedDensity] at hs hn ⊢
    nlinarith
  · have hs := Real.sq_sqrt (show (0 : ℝ) ≤ (627 / 100) ^ 2 - 2 * (627 / 100) * 2 by norm_num)
    have hn := Real.sqrt_nonneg ((627 / 100 : ℝ) ^ 2 - 2 * (627 / 100) * 2)
    norm_num [retainedDensity] at hs hn ⊢
    nlinarith

assert_no_sorry extraction_error
assert_no_sorry extraction_weight
assert_no_sorry district_order_all_range
assert_no_sorry extraction_hypotheses
assert_no_sorry district_order_rpow
assert_no_sorry retained_density_bounds
#print axioms extraction_error
#print axioms extraction_weight
#print axioms district_order_all_range
#print axioms extraction_hypotheses
#print axioms district_order_rpow
#print axioms retained_density_bounds

end
end HadwigerConstant.Arithmetic.DistrictParameters
