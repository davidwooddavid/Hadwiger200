import HadwigerConstant.FiniteColouring.Parameters

/-! # Turning the complete final entry table into the actual separation hypotheses -/
set_option autoImplicit false
namespace HadwigerConstant.FiniteColouring
open Arithmetic.Assembly Arithmetic.EntryMargins

lemma child_entry_ready (listCase : Bool) (i : Fin 24) {t reserve z : ℝ}
    (ht : 1 ≤ t) (hReserve : 0 ≤ reserve)
    (hz : (historyCoefficient+finalCoefficient listCase-cost listCase (finalNode i).dropLast)*t+reserve ≤ z) :
    historyCoefficient*t+t*charge listCase (finalNode i)+t+(52001 : ℝ)/1000*t ≤ z ∧
      historyCoefficient*t+t*threshold listCase (finalNode i)+1 ≤ z := by
  obtain ⟨hD,hT⟩ := final_entry_ready listCase i ht
  have hDa := mul_nonneg hD.le (show 0 ≤ t by linarith)
  dsimp [finalDistrictMargin,districtMargin] at hDa
  dsimp [finalExtractionMargin,extractionMargin] at hT
  dsimp [cost,charge,threshold] at hz ⊢
  constructor <;> nlinarith

lemma child_available (listCase : Bool) (i : Fin 24) {t reserve z child : ℝ}
    (hz : (historyCoefficient+finalCoefficient listCase-cost listCase (finalNode i).dropLast)*t+reserve ≤ z)
    (hChild : z-historyCoefficient*t-t*charge listCase (finalNode i)-
      (if (finalNode i).getLast! then t else 0) ≤ child) :
    (historyCoefficient+finalCoefficient listCase-cost listCase (finalNode i))*t+reserve ≤ child := by
  have hCost : cost listCase (finalNode i)*t=cost listCase (finalNode i).dropLast*t+
      historyCoefficient*t+t*charge listCase (finalNode i)+(if (finalNode i).getLast! then t else 0) := by
    rw [cost_edge]
    split_ifs <;> ring
  nlinarith

end HadwigerConstant.FiniteColouring
