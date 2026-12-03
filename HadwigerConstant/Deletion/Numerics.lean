import HadwigerConstant.Extraction.ImprovedParameters

/-!
# The all-range deletion reserve and finite failure budget

These are `del:rounding` and `del:union` from paper Section6.3. All
comparisons hold throughout t>=exp740, d in[0,7] and lam in[0,30].
-/

set_option autoImplicit false
namespace HadwigerConstant.Deletion
open Extraction

theorem deletion_rounding {t : ℝ} (ht : Real.exp 740 ≤ t) :
    2 * t ^ (9 / 10 : ℝ) + 2 ≤ t / 1000 := by
  have hreserve := reserved_rounding_reserve ht
  have hpow := Real.rpow_nonneg (show 0 ≤ t from (Real.exp_pos _).le.trans ht) (9 / 10 : ℝ)
  have htpos := (Real.exp_pos _).trans_le ht
  linarith

theorem deletion_failure_budget_exp {r d lam : ℝ} (hr : 740 ≤ r)
    (_hd : 0 ≤ d) (hd7 : d ≤ 7) (hlam : 0 ≤ lam) (hlam30 : lam ≤ 30) :
    (Real.exp (6 * r / 5) + (d * Real.exp r + 1) * Real.exp (12 * r / 5) / 2) *
      Real.exp (-Real.exp (4 * r / 5) / (2 * lam + 2)) < 1 := by
  have hr0 : 0 ≤ r := by linarith
  have ht1 : 1 ≤ Real.exp r := Real.one_le_exp_iff.mpr hr0
  have hden0 : 0 < 2 * lam + 2 := by linarith
  have hsmall : (62 : ℝ) ≤ Real.exp (r / 10) := by
    have h := Real.add_one_le_exp (r / 10)
    linarith
  have hsplit : Real.exp (4 * r / 5) =
      Real.exp (7 * r / 10) * Real.exp (r / 10) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have hrate : Real.exp (7 * r / 10) ≤ Real.exp (4 * r / 5) / (2 * lam + 2) := by
    apply (le_div_iff₀ hden0).mpr
    rw [hsplit]
    exact mul_le_mul_of_nonneg_left (by linarith : 2 * lam + 2 ≤ Real.exp (r / 10))
      (Real.exp_pos _).le
  have hpow := Real.pow_div_factorial_le_exp (7 * r / 10) (by linarith : 0 ≤ 7 * r / 10) 2
  norm_num [Nat.factorial] at hpow
  have hrr := mul_nonneg (sub_nonneg.mpr hr) hr0
  have hlinear : 6 + 17 * r / 5 < Real.exp (7 * r / 10) := by nlinarith
  have hfirst : Real.exp (6 * r / 5) ≤ Real.exp (17 * r / 5) :=
    Real.exp_le_exp.mpr (by linarith)
  have htail : (d * Real.exp r + 1) * Real.exp (12 * r / 5) / 2 ≤
      4 * Real.exp (17 * r / 5) := by
    have hdscale := mul_le_mul_of_nonneg_right hd7 (Real.exp_pos r).le
    have heq : Real.exp r * Real.exp (12 * r / 5) = Real.exp (17 * r / 5) := by
      rw [← Real.exp_add]
      congr 1
      ring
    have hb := mul_le_mul_of_nonneg_right (show d * Real.exp r + 1 ≤ 8 * Real.exp r by linarith)
      (Real.exp_pos (12 * r / 5)).le
    nlinarith
  have hfactor : Real.exp (6 * r / 5) + (d * Real.exp r + 1) * Real.exp (12 * r / 5) / 2 ≤
      5 * Real.exp (17 * r / 5) := by linarith
  calc
    _ ≤ 5 * Real.exp (17 * r / 5) * Real.exp (-Real.exp (4 * r / 5) / (2 * lam + 2)) :=
      mul_le_mul_of_nonneg_right hfactor (Real.exp_pos _).le
    _ < Real.exp 6 * Real.exp (17 * r / 5) * Real.exp (-Real.exp (4 * r / 5) / (2 * lam + 2)) := by
      gcongr
      linarith [exp_six_gt_144]
    _ = Real.exp (6 + 17 * r / 5 - Real.exp (4 * r / 5) / (2 * lam + 2)) := by
      rw [← Real.exp_add, ← Real.exp_add]
      congr 1
      ring
    _ < 1 := Real.exp_lt_one_iff.mpr (by linarith)

theorem deletion_failure_budget {t d lam : ℝ} (ht : Real.exp 740 ≤ t)
    (hd : 0 ≤ d) (hd7 : d ≤ 7) (hlam : 0 ≤ lam) (hlam30 : lam ≤ 30) :
    (t ^ (6 / 5 : ℝ) + (d * t + 1) * t ^ (12 / 5 : ℝ) / 2) *
      Real.exp (-t ^ (4 / 5 : ℝ) / (2 * lam + 2)) < 1 := by
  have htpos : 0 < t := (Real.exp_pos _).trans_le ht
  have hlog : 740 ≤ Real.log t := by
    simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos 740) ht
  have hpow (a : ℝ) : t ^ a = Real.exp (a * Real.log t) := by
    rw [Real.rpow_def_of_pos htpos, mul_comm]
  have h := deletion_failure_budget_exp hlog hd hd7 hlam hlam30
  rw [Real.exp_log htpos] at h
  rw [hpow, hpow, hpow]
  have hid (a : ℝ) : a / 5 * Real.log t = a * Real.log t / 5 := by ring
  simpa only [hid] using h

assert_no_sorry deletion_rounding
assert_no_sorry deletion_failure_budget_exp
assert_no_sorry deletion_failure_budget
#print axioms deletion_failure_budget
end HadwigerConstant.Deletion
