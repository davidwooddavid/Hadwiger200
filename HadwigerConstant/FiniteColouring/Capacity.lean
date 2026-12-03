import HadwigerConstant.FiniteColouring.Parameters

/-! # The final leaf reserve absorbs the actual four-unit rounding error -/
set_option autoImplicit false
namespace HadwigerConstant.FiniteColouring
open Arithmetic.Assembly Arithmetic.EntryMargins

lemma leaf_threshold (listCase : Bool) (i : Fin 13) {t child : ℕ}
    (hRound : |(child : ℝ)-finalLoad listCase i*t| ≤ 4) :
    Recursion.psi listCase child t ≤
      (historyCoefficient+finalCoefficient listCase-cost listCase (finalWord i))*t+
        10000*(paperReserveThreshold : ℝ)+2000 := by
  have hC := (recursive_coefficient_pos listCase).le
  have hcap := final_capacity_identity listCase i
  have hRoundUpper : (child : ℝ) ≤ finalLoad listCase i*t+4 := by
    have h := (abs_le.mp hRound).2
    linarith
  have h4C : 4*recursiveCoefficient listCase<2000 := by
    cases listCase <;> norm_num [recursiveCoefficient,ordinaryRecursiveCoefficient,listRecursiveCoefficient]
  have hb := final_threshold_after_rounding hC hcap hRoundUpper h4C
    (x:=historyCoefficient) (R:=10000*(paperReserveThreshold : ℝ))
  have hMin : ((min child paperReserveThreshold : ℕ) : ℝ) ≤ paperReserveThreshold := by
    exact_mod_cast Nat.min_le_right child paperReserveThreshold
  dsimp [Recursion.psi]
  change historyCoefficient*t+recursiveCoefficient listCase*child+10000*(min child paperReserveThreshold : ℕ) ≤ _
  change historyCoefficient*t+recursiveCoefficient listCase*child+10000*(paperReserveThreshold : ℝ)<
    (historyCoefficient+finalCoefficient listCase-cost listCase (finalWord i))*t+10000*(paperReserveThreshold : ℝ)+2000 at hb
  linarith

end HadwigerConstant.FiniteColouring
