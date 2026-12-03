import HadwigerConstant.Arithmetic.IntermediateDensityRows

/-!
# Exact four-row failure and expectation bounds

Rational powers and mathlib's certified exp(1) bounds verify the finite
table. The final expectation estimate needs only exp(12)>2^12.
No floating-point calculation or native decision procedure is used.
-/

set_option autoImplicit false
namespace HadwigerConstant.Arithmetic.IntermediateDensity

theorem exp_nat_le_rational (a : ℕ) :
    Real.exp (a : ℝ) ≤ (2718282 / 1000000 : ℝ) ^ a := by
  calc
    Real.exp (a : ℝ) = (Real.exp 1) ^ a := by
      simpa only [mul_one] using Real.exp_nat_mul 1 a
    _ ≤ _ := pow_le_pow_left₀ (Real.exp_pos 1).le
      (Real.exp_one_lt_d9.le.trans (by norm_num)) a

set_option maxRecDepth 4000 in
set_option maxHeartbeats 800000 in
/-- The literal unsuitable-block probability in every row is less
than0.008514, which also proves the paper's0.00852 bound. -/
theorem row_unsuitable_bound (r : Arithmetic.IntermediateDensityRow) :
    Real.exp (rowAlpha r : ℝ) * (1 - rowP r) ^ rowB r +
      (rowB r : ℝ) * Nat.choose (rowB r - 1) 4 * (1 - rowP r) ^ (rowB r - 5) <
        (4257 / 500000 : ℝ) := by
  have hnonneg : 0 ≤ (1 - rowP r) ^ rowB r := by
    exact pow_nonneg (by have h := (row_bounds r).2.1; linarith) _
  have hupper := mul_le_mul_of_nonneg_right (exp_nat_le_rational (rowAlpha r)) hnonneg
  have hcertificate :
      (2718282 / 1000000 : ℝ) ^ rowAlpha r * (1 - rowP r) ^ rowB r +
        (rowB r : ℝ) * Nat.choose (rowB r - 1) 4 * (1 - rowP r) ^ (rowB r - 5) <
          (4257 / 500000 : ℝ) := by
    fin_cases r <;> norm_num [rowP, rowB, rowAlpha, Nat.choose]
  linarith only [hupper, hcertificate]

theorem row_unsuitable_source_bound (r : Arithmetic.IntermediateDensityRow) :
    Real.exp (rowAlpha r : ℝ) * (1 - rowP r) ^ rowB r +
      (rowB r : ℝ) * Nat.choose (rowB r - 1) 4 * (1 - rowP r) ^ (rowB r - 5) <
        (213 / 25000 : ℝ) := by
  have := row_unsuitable_bound r
  linarith

theorem exp_neg_twelve_lt : Real.exp (-12) < (1 / 4096 : ℝ) := by
  have hpow : (4096 : ℝ) < Real.exp 12 := by
    have h := pow_lt_pow_left₀ Real.exp_one_gt_two (show (0 : ℝ) ≤ 2 by norm_num)
      (show (12 : ℕ) ≠ 0 by norm_num)
    norm_num only [show (2 : ℝ) ^ 12 = 4096 by norm_num] at h
    simpa only [← Real.exp_nat_mul, Nat.cast_ofNat, mul_one] using h
  rw [Real.exp_neg]
  simpa only [one_div] using one_div_lt_one_div_of_lt (by norm_num : (0 : ℝ) < 4096) hpow

/-- The final first-moment coefficient in final:intermediate-density. -/
theorem final_expectation_coefficient :
    (1021 / 1000 : ℝ) * (213 / 25000) + (1021 / 1000) ^ 2 * Real.exp (-12) <
      (9 / 1000 : ℝ) := by
  nlinarith only [exp_neg_twelve_lt]

end HadwigerConstant.Arithmetic.IntermediateDensity
