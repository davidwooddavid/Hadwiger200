import HadwigerConstant.Arithmetic.EntryMargins
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# The arithmetic assembly in paper Lemma `finite:uniform`

This module proves the three-range numerical argument for real numbers `h`
and `z`, with `h ≥ 1` and excluded order `t = h + 1`. The finite bound and
the two small-order bounds remain explicit hypotheses. In the paper these
inputs come from graph colouring and excluded-minor density theorems.
No graph-theoretic input is proved or declared as an axiom here.
-/

namespace HadwigerConstant.Arithmetic.Uniformisation

open HadwigerConstant.Arithmetic.Assembly
open HadwigerConstant.Arithmetic.EntryMargins
open scoped BigOperators

noncomputable section

set_option maxHeartbeats 2000000

/-- Paper `finite:uniform`: the small-order coefficient is below 61. -/
theorem small_order_coefficient : (18 : ℝ) * Real.sqrt 11 + 1 < 61 := by
  have hsq := Real.sq_sqrt (show (0 : ℝ) ≤ 11 by norm_num)
  have hnonnegative := Real.sqrt_nonneg (11 : ℝ)
  nlinarith

/--
The first 100 Taylor terms at 11 exceed 45001. Computing the first 20
terms suffices, because every omitted term from 20 to 99 is nonnegative.
This is the finite certificate described in paper `finite:uniform`.
-/
theorem exp_eleven_taylor_lower :
    (45001 : ℝ) < ∑ i ∈ Finset.range 100, (11 : ℝ) ^ i / (Nat.factorial i : ℝ) := by
  have h20 : (45001 : ℝ) <
      ∑ i ∈ Finset.range 20, (11 : ℝ) ^ i / (Nat.factorial i : ℝ) := by
    norm_num [Finset.sum_range_succ, Nat.factorial]
  have hsubset :
      (∑ i ∈ Finset.range 20, (11 : ℝ) ^ i / (Nat.factorial i : ℝ)) ≤
        ∑ i ∈ Finset.range 100, (11 : ℝ) ^ i / (Nat.factorial i : ℝ) := by
    apply Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.range_mono (show 20 ≤ 100 by norm_num))
    intro i _ _
    positivity
  exact lt_of_lt_of_le h20 hsubset

/-- Paper `finite:uniform`: the exponential endpoint estimate. -/
theorem exp_eleven_gt_45001 : (45001 : ℝ) < Real.exp 11 := by
  exact lt_of_lt_of_le exp_eleven_taylor_lower
    (Real.sum_le_exp_of_nonneg (show (0 : ℝ) ≤ 11 by norm_num) 100)

/-- The intermediate-order denominator in paper `finite:uniform` is positive. -/
theorem medium_denominator_pos : 0 < (1 : ℝ) - Real.exp (-11) := by
  have h := Real.exp_lt_one_iff.mpr (show (-11 : ℝ) < 0 by norm_num)
  linarith

/-- Paper `finite:uniform`: the coefficient 180.004 is a strict upper bound. -/
theorem medium_order_coefficient :
    (180 : ℝ) / (1 - Real.exp (-11)) < (180004 : ℝ) / 1000 := by
  have hinverse : Real.exp (-11) < (1 : ℝ) / 45001 := by
    rw [Real.exp_neg]
    simpa only [one_div] using
      (one_div_lt_one_div_of_lt (show (0 : ℝ) < 45001 by norm_num) exp_eleven_gt_45001)
  apply (div_lt_iff₀ medium_denominator_pos).2
  nlinarith

/--
Paper `finite:uniform`, small range. The assumed bound on `z` is precisely
the explicit extremal-colouring input with excluded order `h + 1`.
-/
theorem small_order_ratio {z h : ℝ} (hh : 1 ≤ h)
    (hlog : Real.log (h + 1) ≤ 11)
    (hz : z ≤ 9 * (h + 1) * Real.sqrt (Real.log (h + 1)) + 1) :
    z / h < 61 := by
  have hhpos : 0 < h := by linarith
  have hsqrt := Real.sqrt_le_sqrt hlog
  have hfirst := mul_le_mul_of_nonneg_left hsqrt
    (show 0 ≤ 9 * (h + 1) by nlinarith)
  have hsecond := mul_le_mul_of_nonneg_right
    (show h + 1 ≤ 2 * h by linarith) (Real.sqrt_nonneg (11 : ℝ))
  have hbound : z ≤ (18 * Real.sqrt 11 + 1) * h := by
    nlinarith
  have hratio : z / h ≤ 18 * Real.sqrt 11 + 1 :=
    (div_le_iff₀ hhpos).2 hbound
  exact lt_of_le_of_lt hratio small_order_coefficient

/--
Paper `finite:uniform`, intermediate range. The assumed `180(h+1)` bound
is the graph-theoretic degeneracy/choosability consequence of the density
lemma, which remains explicit here.
-/
theorem medium_order_ratio {z h : ℝ} (hh : 1 ≤ h)
    (hlog : 11 ≤ Real.log (h + 1)) (hz : z ≤ 180 * (h + 1)) :
    z / h < (180004 : ℝ) / 1000 := by
  have hhpos : 0 < h := by linarith
  have htpos : 0 < h + 1 := by linarith
  have htexp := Real.exp_le_exp.mpr hlog
  rw [Real.exp_log htpos] at htexp
  have hproduct : (1 : ℝ) ≤ (h + 1) * Real.exp (-11) := by
    calc
      (1 : ℝ) = Real.exp 11 * Real.exp (-11) := by
        rw [← Real.exp_add]
        norm_num
      _ ≤ (h + 1) * Real.exp (-11) :=
        mul_le_mul_of_nonneg_right htexp (le_of_lt (Real.exp_pos _))
  have hzproduct := mul_le_mul_of_nonneg_right hz (le_of_lt medium_denominator_pos)
  have hbound : z * (1 - Real.exp (-11)) ≤ 180 * h := by
    nlinarith
  have hzdiv : z ≤ (180 * h) / (1 - Real.exp (-11)) :=
    (le_div_iff₀ medium_denominator_pos).2 hbound
  have hratio : z / h ≤ 180 / (1 - Real.exp (-11)) := by
    apply (div_le_iff₀ hhpos).2
    calc
      z ≤ (180 * h) / (1 - Real.exp (-11)) := hzdiv
      _ = (180 / (1 - Real.exp (-11))) * h := by ring
  exact lt_of_le_of_lt hratio medium_order_coefficient

/-- Paper `finite:uniform`, large range, with the finite colouring bound explicit. -/
theorem large_order_ratio {z h M : ℝ} (hh : 1 ≤ h) (hM : M ≤ 300)
    (hlog : 760 < Real.log (h + 1))
    (hz : z ≤ M * (h + 1) + 10000 * (paperReserveThreshold : ℝ) + 2000) :
    z / h < M + 10001 * Real.exp (-20) := by
  have hhpos : 0 < h := by linarith
  have hreserve := finite_reserve_of_log_large hM hh hlog
  calc
    z / h ≤ (M * (h + 1) + 10000 * (paperReserveThreshold : ℝ) + 2000) / h :=
      div_le_div_of_nonneg_right hz (le_of_lt hhpos)
    _ = M + (M + 10000 * (paperReserveThreshold : ℝ) + 2000) / h := by
      field_simp [ne_of_gt hhpos]
      ring
    _ < M + 10001 * Real.exp (-20) := by linarith

/-- The coefficient in paper `finite:uniform`, with 180.004 interpreted exactly. -/
def uniformCoefficient (M : ℝ) : ℝ :=
  max ((180004 : ℝ) / 1000) (M + 10001 * Real.exp (-20))

/--
The pure arithmetic three-range assembly in paper Lemma `finite:uniform`.
The three numerical inputs are assumptions, not unproved graph axioms.
The small and intermediate inputs in the paper follow respectively from
the explicit extremal theorem and the intermediate density theorem.
-/
theorem uniform_of_three_range_inputs {z h M : ℝ} (hh : 1 ≤ h)
    (hM : 0 ≤ M ∧ M ≤ 300)
    (hfinite : z ≤ M * (h + 1) + 10000 * (paperReserveThreshold : ℝ) + 2000)
    (hsmall : Real.log (h + 1) ≤ 11 →
      z ≤ 9 * (h + 1) * Real.sqrt (Real.log (h + 1)) + 1)
    (hmedium : 11 ≤ Real.log (h + 1) → Real.log (h + 1) ≤ 760 →
      z ≤ 180 * (h + 1)) :
    z ≤ uniformCoefficient M * h := by
  have hhpos : 0 < h := by linarith
  apply (div_le_iff₀ hhpos).1
  by_cases hsmallrange : Real.log (h + 1) ≤ 11
  · have hratio := small_order_ratio hh hsmallrange (hsmall hsmallrange)
    have h61 : (61 : ℝ) < (180004 : ℝ) / 1000 := by norm_num
    exact le_trans (le_of_lt (lt_trans hratio h61)) (le_max_left _ _)
  · have hlog11 : 11 ≤ Real.log (h + 1) := le_of_lt (lt_of_not_ge hsmallrange)
    by_cases hmediumrange : Real.log (h + 1) ≤ 760
    · have hratio := medium_order_ratio hh hlog11 (hmedium hlog11 hmediumrange)
      exact le_trans (le_of_lt hratio) (le_max_left _ _)
    · have hlog760 : 760 < Real.log (h + 1) := lt_of_not_ge hmediumrange
      have hratio := large_order_ratio hh hM.2 hlog760 hfinite
      exact le_trans (le_of_lt hratio) (le_max_right _ _)

/-- Paper final proof: the ordinary maximum coefficient is below 199.412. -/
theorem ordinary_uniform_coefficient :
    uniformCoefficient ordinaryLeadingCoefficient < (199412 : ℝ) / 1000 := by
  apply max_lt_iff.mpr
  constructor
  · norm_num
  · exact leading_coefficients_with_exponential_reserve.1

/-- Paper final proof: the list maximum coefficient is below 218.784. -/
theorem list_uniform_coefficient :
    uniformCoefficient listLeadingCoefficient < (218784 : ℝ) / 1000 := by
  apply max_lt_iff.mpr
  constructor
  · norm_num
  · exact leading_coefficients_with_exponential_reserve.2

assert_no_sorry exp_eleven_taylor_lower
assert_no_sorry small_order_ratio
assert_no_sorry medium_order_ratio
assert_no_sorry large_order_ratio
assert_no_sorry uniform_of_three_range_inputs
assert_no_sorry ordinary_uniform_coefficient
assert_no_sorry list_uniform_coefficient

#print axioms uniform_of_three_range_inputs
#print axioms medium_order_coefficient

end

end HadwigerConstant.Arithmetic.Uniformisation
