import HadwigerConstant.Recursion.Parameters

/-! # Turning every exact recursive entry margin into its actual threshold inequalities -/

set_option autoImplicit false
namespace HadwigerConstant.Recursion
open Arithmetic.Assembly Arithmetic.EntryMargins

lemma child_entry_ready (listCase : Bool) (i : Fin 12) {a t θ reserve z : ℝ}
    (ha : 1 ≤ a) (hθ : θ ≤ 2) (hScale : θ*a = t) (hReserve : 0 ≤ reserve)
    (hz : (recursiveCoefficient listCase-initialHostLoss listCase-
      cost listCase θ (recursiveNode i).dropLast)*a+reserve ≤ z) :
    historyCoefficient*t+a*charge listCase θ (recursiveNode i)+a+(52001 : ℝ)/1000*t ≤ z ∧
      historyCoefficient*t+a*threshold listCase (recursiveNode i)+1 ≤ z := by
  obtain ⟨hD, hT⟩ := recursive_entry_ready listCase i hθ ha
  have hDa := mul_nonneg hD.le (show 0 ≤ a by linarith)
  dsimp [recursiveDistrictMargin, districtMargin] at hDa
  dsimp [recursiveExtractionMargin, extractionMargin] at hT
  dsimp [cost, charge, threshold] at hz ⊢
  rw [← hScale]
  constructor <;> nlinarith

/-- The additional right-child loss is accumulated at the unchanged
parent scale a. This proves the exact invariant passed to every child. -/
lemma child_available (listCase : Bool) (i : Fin 12) {a t θ reserve z child : ℝ}
    (hScale : θ*a = t)
    (hz : (recursiveCoefficient listCase-initialHostLoss listCase-
      cost listCase θ (recursiveNode i).dropLast)*a+reserve ≤ z)
    (hChild : z-historyCoefficient*t-a*charge listCase θ (recursiveNode i)-
      (if (recursiveNode i).getLast! then a else 0) ≤ child) :
    (recursiveCoefficient listCase-initialHostLoss listCase-
      cost listCase θ (recursiveNode i))*a+reserve ≤ child := by
  have hCost : cost listCase θ (recursiveNode i)*a =
      cost listCase θ (recursiveNode i).dropLast*a+historyCoefficient*t+
        a*charge listCase θ (recursiveNode i)+(if (recursiveNode i).getLast! then a else 0) := by
    rw [cost_edge, ← hScale]
    split_ifs <;> ring
  nlinarith

assert_no_sorry child_entry_ready
assert_no_sorry child_available
#print axioms child_entry_ready
end HadwigerConstant.Recursion
