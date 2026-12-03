import HadwigerConstant.Arithmetic.HistoryEstimates
import HadwigerConstant.Deletion.Incidence

/-!
# The full-range small-set estimate for the initial junction

This bounds the three literal summands in equation list:junctionsize.
Their polynomial-times-exponential upper bound is monotone throughout
u>=740. No endpoint sampling or floating-point computation is used.
-/
set_option autoImplicit false
namespace HadwigerConstant.Recursion
open Arithmetic.HistoryEstimates Deletion
noncomputable section

lemma junction_normalized_bound {u : ℝ} (hu : 740 ≤ u) :
    (1+incidenceFactor u)*
      (4*(10 : ℝ)^16*(u+Real.log 4)+4+4*incidenceFactor u)*Real.exp (-(1/5 : ℝ)*u)<1 := by
  have hu0 : (0 : ℝ) ≤ u := by linarith
  have hLog : Real.log (4 : ℝ) ≤ 3 := by
    have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ)<4)
    linarith
  have hf := (incidence_factor_bound hu).2
  have hf0 := (incidence_factor_bound hu).1
  have hInside : 4*(10 : ℝ)^16*(u+Real.log 4)+4+4*incidenceFactor u ≤ 5*10^16*u := by
    have hf' : incidenceFactor u ≤ (4097/1000 : ℝ)*10^13*u := by linarith
    norm_num at *
    linarith
  have hProduct : (1+incidenceFactor u)*
      (4*(10 : ℝ)^16*(u+Real.log 4)+4+4*incidenceFactor u) ≤ 3*10^30*u^2 := by
    calc
      _ ≤ ((4097/1000 : ℝ)*10^13*u)*(5*10^16*u) :=
        mul_le_mul hf hInside (by positivity) (by positivity)
      _ ≤ 3*10^30*u^2 := by nlinarith [sq_nonneg u]
  have hMon := pow_mul_exp_neg_antitone (n:=2) (α:=(1/5 : ℝ))
    (by norm_num : (0 : ℝ)<740) hu (by norm_num)
  have hEnd : (3 : ℝ)*10^30*(740:ℝ)^2*Real.exp (-(1/5 : ℝ)*740)<1 := by
    have he := history_endpoint_exponentials.2
    rw [show -(1/5 : ℝ)*740=-(148:ℝ) by norm_num,Real.exp_neg]
    have hp := Real.exp_pos (148 : ℝ)
    apply (div_lt_iff₀ hp).2
    norm_num at he ⊢
    linarith
  have hExp := Real.exp_nonneg (-(1/5 : ℝ)*u)
  have hMul := mul_le_mul_of_nonneg_right hProduct hExp
  have hMon' := mul_le_mul_of_nonneg_left hMon (show (0 : ℝ) ≤ 3*10^30 by norm_num)
  nlinarith

/-- The exact three-term upper bound in list:junctionsize is small
for every h>=exp740, with the same f_h as the deletion lemma. -/
theorem junction_reserve_bound {h : ℝ} (hh : Real.exp 740 ≤ h) :
    (1+incidenceCoefficient h (1/1000)) *
      (4*(10 : ℝ)^16*h*Real.log (4*h)+4*h+4*h*incidenceCoefficient h (1/1000)) ≤
        h^(6/5 : ℝ) := by
  have hp : 0<h := (Real.exp_pos _).trans_le hh
  have hu : 740 ≤ Real.log h := by
    simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos 740) hh
  have hNorm := junction_normalized_bound hu
  rw [← incidenceCoefficient_star h] at hNorm
  have hLog : Real.log (4*h)=Real.log 4+Real.log h := Real.log_mul (by norm_num) (ne_of_gt hp)
  have hPower : h^(6/5 : ℝ)=h*Real.exp ((1/5 : ℝ)*Real.log h) := by
    rw [Real.rpow_def_of_pos hp]
    calc
      Real.exp (Real.log h*(6/5 : ℝ)) = Real.exp (Real.log h+(1/5 : ℝ)*Real.log h) := by congr 1; ring
      _ = h*Real.exp ((1/5 : ℝ)*Real.log h) := by rw [Real.exp_add,Real.exp_log hp]
  rw [hLog,hPower]
  rw [show -(1/5 : ℝ)*Real.log h=-((1/5 : ℝ)*Real.log h) by ring,Real.exp_neg,← div_eq_mul_inv] at hNorm
  have hExp := Real.exp_pos ((1/5 : ℝ)*Real.log h)
  have hNum := (div_lt_one hExp).mp hNorm
  nlinarith

assert_no_sorry junction_reserve_bound
#print axioms junction_reserve_bound
end
end HadwigerConstant.Recursion
