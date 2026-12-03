import HadwigerConstant.Arithmetic.EntryMargins
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# All-range numerical bounds for the history deletion

This module formalises the three normalised analytic upper bounds in paper
`hist:size` and Appendix A.1. The combinatorial counting inequality and its
graph-theoretic hypotheses are separate inputs, not conclusions of this module.
Every decimal coefficient below is an exact rational number.
-/

namespace HadwigerConstant.Arithmetic.HistoryEstimates

open HadwigerConstant.Arithmetic.EntryMargins
open scoped BigOperators

noncomputable section

set_option maxHeartbeats 4000000

/-- An elementary all-range monotonicity bound for the functions used in `hist:size`. -/
theorem pow_mul_exp_neg_antitone {u v α : ℝ} {n : ℕ}
    (hu : 0 < u) (huv : u ≤ v) (hscale : (n : ℝ) ≤ α * u) :
    v ^ n * Real.exp (-α * v) ≤ u ^ n * Real.exp (-α * u) := by
  have hratio : v / u ≤ Real.exp ((v - u) / u) := by
    have he := Real.add_one_le_exp ((v - u) / u)
    have hid : (v - u) / u + 1 = v / u := by field_simp; ring
    rwa [hid] at he
  have hpower := pow_le_pow_left₀ (div_nonneg (by linarith : 0 ≤ v) hu.le) hratio n
  rw [← Real.exp_nat_mul] at hpower
  have hscale' : (n : ℝ) / u ≤ α := (div_le_iff₀ hu).mpr hscale
  have hexponent : (n : ℝ) * ((v - u) / u) ≤ α * (v - u) := by
    calc
      (n : ℝ) * ((v - u) / u) = ((n : ℝ) / u) * (v - u) := by ring
      _ ≤ α * (v - u) := mul_le_mul_of_nonneg_right hscale' (sub_nonneg.mpr huv)
  have hbound := le_trans hpower (Real.exp_le_exp.mpr hexponent)
  have hproduct := mul_le_mul_of_nonneg_right hbound (Real.exp_nonneg (-α * v))
  have hexp : Real.exp (α * (v - u)) * Real.exp (-α * v) =
      Real.exp (-α * u) := by
    rw [← Real.exp_add]
    congr 1
    ring
  rw [hexp] at hproduct
  have hfinal := mul_le_mul_of_nonneg_right hproduct (pow_nonneg hu.le n)
  calc
    v ^ n * Real.exp (-α * v) =
        ((v / u) ^ n * Real.exp (-α * v)) * u ^ n := by
      rw [div_pow]
      field_simp
    _ ≤ Real.exp (-α * u) * u ^ n := hfinal
    _ = u ^ n * Real.exp (-α * u) := mul_comm _ _

/-- The district contribution in the normalised count of paper `hist:size`. -/
def districtTerm (u : ℝ) : ℝ :=
  ((2049 : ℝ) / 1000 * 10 ^ 17) * u ^ 5 * Real.exp (-(7 / 50 : ℝ) * u)

/-- The tip-set and path-end contribution in paper `hist:size`. -/
def endpointTerm (u : ℝ) : ℝ :=
  ((1845 : ℝ) / 1000 * 10 ^ 18) * u ^ 5 * Real.exp (-(1 / 5 : ℝ) * u)

/-- The exceptional-vertex contribution in paper `hist:size`. -/
def exceptionalTerm (u : ℝ) : ℝ :=
  ((336 : ℝ) / 100 * 10 ^ 35) * u ^ 10 * Real.exp (-(1 / 5 : ℝ) * u)

/-- All three actual history upper bounds decrease throughout the paper's range. -/
theorem history_terms_antitone {u v : ℝ} (hu : 740 ≤ u) (huv : u ≤ v) :
    districtTerm v ≤ districtTerm u ∧ endpointTerm v ≤ endpointTerm u ∧
      exceptionalTerm v ≤ exceptionalTerm u := by
  have h₁ := pow_mul_exp_neg_antitone (n := 5) (α := (7 / 50 : ℝ))
    (by linarith : 0 < u) huv (by norm_num; linarith)
  have h₂ := pow_mul_exp_neg_antitone (n := 5) (α := (1 / 5 : ℝ))
    (by linarith : 0 < u) huv (by norm_num; linarith)
  have h₃ := pow_mul_exp_neg_antitone (n := 10) (α := (1 / 5 : ℝ))
    (by linarith : 0 < u) huv (by norm_num; linarith)
  constructor
  · simpa [districtTerm, mul_assoc] using
      mul_le_mul_of_nonneg_left h₁ (by norm_num : 0 ≤ (2049 : ℝ) / 1000 * 10 ^ 17)
  constructor
  · simpa [endpointTerm, mul_assoc] using
      mul_le_mul_of_nonneg_left h₂ (by norm_num : 0 ≤ (1845 : ℝ) / 1000 * 10 ^ 18)
  · simpa [exceptionalTerm, mul_assoc] using
      mul_le_mul_of_nonneg_left h₃ (by norm_num : 0 ≤ (336 : ℝ) / 100 * 10 ^ 35)

set_option maxRecDepth 8192 in
/-- An exact forty-term Taylor certificate used for the history endpoint. -/
theorem exp_nine_and_quarter_lower : (20809 : ℝ) / 2 < Real.exp (37 / 4 : ℝ) := by
  have hsum := Real.sum_le_exp_of_nonneg (show (0 : ℝ) ≤ 37 / 4 by norm_num) 40
  have hcalc : (20809 : ℝ) / 2 <
      ∑ i ∈ Finset.range 40, (37 / 4 : ℝ) ^ i / (Nat.factorial i : ℝ) := by
    norm_num [Finset.sum_range_succ, Nat.factorial]
  exact lt_of_lt_of_le hcalc hsum

/-- Exact lower bounds for the exponentials appearing at `u=740`. -/
theorem history_endpoint_exponentials :
    (148 : ℝ) ^ 20 < Real.exp (518 / 5 : ℝ) ∧
      ((20809 : ℝ) / 2) ^ 16 < Real.exp (148 : ℝ) := by
  constructor
  · have hp := pow_lt_pow_left₀ exp_five_gt_148 (by norm_num : (0 : ℝ) ≤ 148)
      (by norm_num : (20 : ℕ) ≠ 0)
    have he := Real.exp_nat_mul (5 : ℝ) 20
    norm_num at he
    rw [← he] at hp
    exact lt_trans hp (Real.exp_lt_exp.mpr (by norm_num))
  · have hp := pow_lt_pow_left₀ exp_nine_and_quarter_lower
      (by norm_num : (0 : ℝ) ≤ 20809 / 2) (by norm_num : (16 : ℕ) ≠ 0)
    have he := Real.exp_nat_mul (37 / 4 : ℝ) 16
    norm_num at he
    rwa [← he] at hp

/-- Rational endpoint certificates imply the paper's strict sum bound. -/
theorem history_endpoint_bounds :
    districtTerm 740 < 1 / 10 ^ 11 ∧ endpointTerm 740 < 1 / 10 ^ 20 ∧
      exceptionalTerm 740 < 8779 / 10000 := by
  have he₁ := history_endpoint_exponentials.1
  have he₂ := history_endpoint_exponentials.2
  have hp₁ := Real.exp_pos (518 / 5 : ℝ)
  have hp₂ := Real.exp_pos (148 : ℝ)
  constructor
  · norm_num [districtTerm, Real.exp_neg] at ⊢
    apply (div_lt_iff₀ hp₁).mpr
    norm_num at he₁ ⊢
    nlinarith
  constructor
  · norm_num [endpointTerm, Real.exp_neg] at ⊢
    apply (div_lt_iff₀ hp₂).mpr
    norm_num at he₂ ⊢
    nlinarith
  · norm_num [exceptionalTerm, Real.exp_neg] at ⊢
    apply (div_lt_iff₀ hp₂).mpr
    norm_num at he₂ ⊢
    nlinarith

/-- Paper `hist:size`: the three normalised upper bounds sum to less than 0.878 for all u≥740. -/
theorem history_normalized_sum {u : ℝ} (hu : 740 ≤ u) :
    districtTerm u + endpointTerm u + exceptionalTerm u < (439 : ℝ) / 500 := by
  have hm := history_terms_antitone (le_refl (740 : ℝ)) hu
  have hb := history_endpoint_bounds
  linarith [hm.1, hm.2.1, hm.2.2, hb.1, hb.2.1, hb.2.2]

/-- Coefficient bounds for all three terms of the corrected count in `hist:size`. -/
theorem history_count_coefficients {u R f : ℝ} (hu : 740 ≤ u)
    (hR₀ : 0 ≤ R) (hR : R ≤ 5001 * u ^ 4) (hf₀ : 0 ≤ f)
    (hf : 1 + f ≤ ((4097 : ℝ) / 1000 * 10 ^ 13) * u) :
    (1 + f) * R ≤ ((2049 : ℝ) / 1000 * 10 ^ 17) * u ^ 5 ∧
      (1 + f) * (8 * R + 3) ≤ ((1845 : ℝ) / 1000 * 10 ^ 18) * u ^ 5 ∧
      (1 + f) * (3 * R + 1) * (2 * R + 1) * f ≤
        ((336 : ℝ) / 100 * 10 ^ 35) * u ^ 10 := by
  have hu₀ : 0 ≤ u := by linarith
  have hu₄ : 1 ≤ u ^ 4 := one_le_pow₀ (by linarith : 1 ≤ u)
  have hR₂ : 8 * R + 3 ≤ 40011 * u ^ 4 := by linarith
  have hR₃ : 3 * R + 1 ≤ 15004 * u ^ 4 := by linarith
  have hR₄ : 2 * R + 1 ≤ 10003 * u ^ 4 := by linarith
  have hf' : f ≤ ((4097 : ℝ) / 1000 * 10 ^ 13) * u := by linarith
  constructor
  · calc
      (1 + f) * R ≤ (((4097 : ℝ) / 1000 * 10 ^ 13) * u) *
          (5001 * u ^ 4) := mul_le_mul hf hR hR₀ (by positivity)
      _ ≤ ((2049 : ℝ) / 1000 * 10 ^ 17) * u ^ 5 := by
        ring_nf
        nlinarith [pow_nonneg hu₀ 5]
  constructor
  · calc
      (1 + f) * (8 * R + 3) ≤ (((4097 : ℝ) / 1000 * 10 ^ 13) * u) *
          (40011 * u ^ 4) := mul_le_mul hf hR₂ (by positivity) (by positivity)
      _ ≤ ((1845 : ℝ) / 1000 * 10 ^ 18) * u ^ 5 := by
        ring_nf
        nlinarith [pow_nonneg hu₀ 5]
  · calc
      (1 + f) * (3 * R + 1) * (2 * R + 1) * f ≤
          ((((4097 : ℝ) / 1000 * 10 ^ 13) * u) * (15004 * u ^ 4)) *
            (10003 * u ^ 4) * (((4097 : ℝ) / 1000 * 10 ^ 13) * u) := by
        gcongr
      _ ≤ ((336 : ℝ) / 100 * 10 ^ 35) * u ^ 10 := by
        ring_nf
        nlinarith [pow_nonneg hu₀ 10]

/-- The full corrected history count, written with `t=exp u`. -/
def historyCount (u R f : ℝ) : ℝ :=
  (1 + f) * (R * Real.exp ((53 / 50 : ℝ) * u) + (8 * R + 3) * Real.exp u +
    (3 * R + 1) * (2 * R + 1) * Real.exp u * f)

/-- The three displayed analytic terms really bound the complete normalised count. -/
theorem history_count_normalized {u R f : ℝ} (hu : 740 ≤ u)
    (hR₀ : 0 ≤ R) (hR : R ≤ 5001 * u ^ 4) (hf₀ : 0 ≤ f)
    (hf : 1 + f ≤ ((4097 : ℝ) / 1000 * 10 ^ 13) * u) :
    historyCount u R f / Real.exp ((6 / 5 : ℝ) * u) ≤
      districtTerm u + endpointTerm u + exceptionalTerm u := by
  have hc := history_count_coefficients hu hR₀ hR hf₀ hf
  have he₁ : Real.exp ((53 / 50 : ℝ) * u) =
      Real.exp ((6 / 5 : ℝ) * u) * Real.exp (-(7 / 50 : ℝ) * u) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have he₂ : Real.exp u =
      Real.exp ((6 / 5 : ℝ) * u) * Real.exp (-(1 / 5 : ℝ) * u) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have hid : historyCount u R f / Real.exp ((6 / 5 : ℝ) * u) =
      (1 + f) * R * Real.exp (-(7 / 50 : ℝ) * u) +
      (1 + f) * (8 * R + 3) * Real.exp (-(1 / 5 : ℝ) * u) +
      ((1 + f) * (3 * R + 1) * (2 * R + 1) * f) *
        Real.exp (-(1 / 5 : ℝ) * u) := by
    unfold historyCount
    rw [he₁, he₂]
    field_simp
  rw [hid]
  unfold districtTerm endpointTerm exceptionalTerm
  exact add_le_add (add_le_add
    (mul_le_mul_of_nonneg_right hc.1 (Real.exp_nonneg _))
    (mul_le_mul_of_nonneg_right hc.2.1 (Real.exp_nonneg _)))
    (mul_le_mul_of_nonneg_right hc.2.2 (Real.exp_nonneg _))

/-- The analytic counting budget holds for every real `u≥740`, not just the endpoint. -/
theorem history_count_bound {u R f : ℝ} (hu : 740 ≤ u)
    (hR₀ : 0 ≤ R) (hR : R ≤ 5001 * u ^ 4) (hf₀ : 0 ≤ f)
    (hf : 1 + f ≤ ((4097 : ℝ) / 1000 * 10 ^ 13) * u) :
    historyCount u R f < Real.exp ((6 / 5 : ℝ) * u) := by
  have h := lt_of_le_of_lt (history_count_normalized hu hR₀ hR hf₀ hf)
    (history_normalized_sum hu)
  have hsmall : historyCount u R f / Real.exp ((6 / 5 : ℝ) * u) < 1 := by
    linarith
  exact (div_lt_one (Real.exp_pos _)).mp hsmall

/-- The paper's incidence coefficient `f_t`, as a function of `u=log t`. -/
def incidenceFactor (u : ℝ) : ℝ := 10 ^ 6 * (6400 : ℝ) ^ 2 * u + 2000

/-- The actual number of history rounds, with the ceiling retained exactly. -/
def historyRounds (u : ℝ) : ℝ :=
  (⌈100 * u ^ 2⌉₊ : ℝ) * ((⌈100 * u ^ 2⌉₊ : ℝ) + 1) / 2

/-- The ceiling in the history-round definition obeys the paper's all-range bound. -/
theorem history_rounds_bound {u : ℝ} (hu : 740 ≤ u) :
    0 ≤ historyRounds u ∧ historyRounds u ≤ 5001 * u ^ 4 := by
  have hu₀ : 0 ≤ u := by linarith
  have hu₂ : (151 : ℝ) ≤ u ^ 2 := by nlinarith
  have hceil : (⌈100 * u ^ 2⌉₊ : ℝ) ≤ 100 * u ^ 2 + 1 :=
    le_of_lt (Nat.ceil_lt_add_one (by positivity))
  have hm₀ : (0 : ℝ) ≤ (⌈100 * u ^ 2⌉₊ : ℝ) := by positivity
  have hm₂ := pow_le_pow_left₀ hm₀ hceil 2
  have hquartic : 150 * u ^ 2 + 1 ≤ u ^ 4 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hu₂) (sq_nonneg u)]
  constructor
  · unfold historyRounds
    positivity
  · unfold historyRounds
    nlinarith

/-- The actual incidence coefficient satisfies the stated bound throughout `u≥740`. -/
theorem incidence_factor_bound {u : ℝ} (hu : 740 ≤ u) :
    0 ≤ incidenceFactor u ∧
      1 + incidenceFactor u ≤ ((4097 : ℝ) / 1000 * 10 ^ 13) * u := by
  unfold incidenceFactor
  constructor <;> norm_num <;> linarith

/-- The full corrected budget, with the actual round count and incidence factor. -/
theorem actual_history_budget {u : ℝ} (hu : 740 ≤ u) :
    historyCount u (historyRounds u) (incidenceFactor u) <
      Real.exp ((6 / 5 : ℝ) * u) := by
  exact history_count_bound hu (history_rounds_bound hu).1 (history_rounds_bound hu).2
    (incidence_factor_bound hu).1 (incidence_factor_bound hu).2

/-- The same complete analytic history budget in the paper's variable `t=exp u`. -/
theorem actual_history_budget_rpow {u : ℝ} (hu : 740 ≤ u) :
    (1 + incidenceFactor u) *
      (historyRounds u * (Real.exp u) ^ (53 / 50 : ℝ) +
        (8 * historyRounds u + 3) * Real.exp u +
        (3 * historyRounds u + 1) * (2 * historyRounds u + 1) *
          Real.exp u * incidenceFactor u) < (Real.exp u) ^ (6 / 5 : ℝ) := by
  simpa only [historyCount, Real.rpow_def_of_pos (Real.exp_pos u), Real.log_exp, mul_comm]
    using actual_history_budget hu

/-- A conditional bridge to the counting step, without asserting the graph-counting premise. -/
theorem normalized_count_lt_one {u N : ℝ} (hu : 740 ≤ u)
    (hcount : N ≤ districtTerm u + endpointTerm u + exceptionalTerm u) : N < 1 := by
  have h := lt_of_le_of_lt hcount (history_normalized_sum hu)
  linarith

assert_no_sorry history_normalized_sum
#print axioms history_normalized_sum
assert_no_sorry history_count_bound
#print axioms history_count_bound
assert_no_sorry actual_history_budget_rpow
#print axioms actual_history_budget_rpow

end
end HadwigerConstant.Arithmetic.HistoryEstimates
