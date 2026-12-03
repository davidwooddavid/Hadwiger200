import HadwigerConstant.Extraction.PrefixIntegral

/-!
# The exact ceiling and strict loss in the improved extraction

These are the all-range numerical estimates in paper7.7. The reserve
3h^(9/10)+1 is absorbed by h/10^6 without floating-point computation.
The loss is the paper's exact E_sigma(k,h).
-/

set_option autoImplicit false
namespace HadwigerConstant.Extraction
open Arithmetic.Assembly

/-- The integer loss used in paper7.6. -/
noncomputable def reservedTemplateLoss (σ h k : ℝ) : ℕ :=
  ⌈2 * k + prefixAverage σ h k + 3 * h ^ (9 / 10 : ℝ)⌉₊

theorem exp_seventy_four_gt : (100000000 : ℝ) < Real.exp 74 := by
  have h := Real.pow_div_factorial_le_exp (74 : ℝ) (by norm_num) 6
  norm_num [Nat.factorial] at h
  linarith

theorem reserved_rounding_reserve {h : ℝ} (hh : Real.exp 740 ≤ h) :
    3 * h ^ (9 / 10 : ℝ) + 1 < h / 1000000 := by
  have hp : 0 < h := (Real.exp_pos _).trans_le hh
  have hlog : 740 ≤ Real.log h := by
    simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos 740) hh
  have hlogsplit : Real.log h = 9 * Real.log h / 10 + Real.log h / 10 := by ring
  have hsmall : (100000000 : ℝ) < Real.exp (Real.log h / 10) :=
    exp_seventy_four_gt.trans_le (Real.exp_le_exp.mpr (by linarith))
  have hω : h ^ (9 / 10 : ℝ) = Real.exp (9 * Real.log h / 10) := by
    rw [Real.rpow_def_of_pos hp]
    congr 1
    ring
  have hprod : h ^ (9 / 10 : ℝ) * Real.exp (Real.log h / 10) = h := by
    rw [hω, ← Real.exp_add, ← hlogsplit, Real.exp_log hp]
  have hωpos : 0 < h ^ (9 / 10 : ℝ) := Real.rpow_pos_of_pos hp _
  have hreserve : 100000000 * h ^ (9 / 10 : ℝ) < h := by nlinarith
  have hlarge : (100000000 : ℝ) < h := by
    have h74 : Real.exp 74 ≤ h := (Real.exp_le_exp.mpr (by norm_num : (74 : ℝ) ≤ 740)).trans hh
    exact exp_seventy_four_gt.trans_le h74
  linarith

theorem reservedTemplateLoss_bounds {σ h k : ℝ} (hσ : 9 ≤ σ)
    (hh : Real.exp 740 ≤ h) (hk : 3 * h / 2 ≤ k) :
    2 * k + prefixAverage σ h k + 3 * h ^ (9 / 10 : ℝ) ≤ reservedTemplateLoss σ h k ∧
    (reservedTemplateLoss σ h k : ℝ) < normalizedLoss k h σ ∧
    normalizedLoss k h σ < 3 * k := by
  have hhpos : 0 < h := (Real.exp_pos _).trans_le hh
  have hkpos : 0 < k := by linarith
  have haverage := prefixAverage_pos hσ hhpos.le hkpos hk
  have hωpos : 0 < h ^ (9 / 10 : ℝ) := Real.rpow_pos_of_pos hhpos _
  have hbase : 0 ≤ 2 * k + prefixAverage σ h k + 3 * h ^ (9 / 10 : ℝ) := by positivity
  refine ⟨Nat.le_ceil _, ?_, ?_⟩
  · have hceil := Nat.ceil_lt_add_one hbase
    have hreserve := reserved_rounding_reserve hh
    change (⌈2 * k + prefixAverage σ h k + 3 * h ^ (9 / 10 : ℝ)⌉₊ : ℝ) < _
    unfold normalizedLoss prefixAverage at *
    linarith
  · have hcoeff := reserve_coefficient_bounds hσ
    have hD : 0 ≤ prefixD σ := by
      unfold prefixD
      exact div_nonneg (sq_nonneg _) (by linarith)
    have hnegative : 0 ≤ prefixD σ * h ^ 2 / k := by positivity
    have hAk : prefixA σ / 2 * k ≤ 9 / 32 * k := by nlinarith
    have hAh : prefixA σ * h ≤ 3 / 8 * k := by nlinarith
    unfold normalizedLoss
    linarith

assert_no_sorry exp_seventy_four_gt
assert_no_sorry reserved_rounding_reserve
assert_no_sorry reservedTemplateLoss_bounds
#print axioms reserved_rounding_reserve
#print axioms reservedTemplateLoss_bounds
end HadwigerConstant.Extraction
