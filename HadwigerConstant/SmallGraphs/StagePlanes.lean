import HadwigerConstant.Combinatorics.FiniteFieldPlanes
import HadwigerConstant.Arithmetic.SmallGraphPrivateOrder

/-! # Exact agreement between the constructed planes and rounded stages -/

namespace HadwigerConstant.SmallGraphs
open Arithmetic.SmallGraphStageParameters Arithmetic.SmallGraphConcentration
open Arithmetic.SmallGraphPrivateRates
open scoped Classical
noncomputable section

lemma stagePlane_order (j : ℕ) : SmallGraphPlanes.stageOrder j = stageD j := by
  rcases j with _ | _ | j
  · norm_num [SmallGraphPlanes.stageOrder, stageD]
  · norm_num [SmallGraphPlanes.stageOrder, stageD]
  · simp only [SmallGraphPlanes.stageOrder, stageD, show j + 2 ≠ 0 by omega, if_false,
      show j + 2 ≠ 1 by omega]

/-- The plane is constructed over the actual prime-power field. -/
noncomputable def stagePlane (j : ℕ) :
    ProjectivePlaneIncidence (SmallGraphPlanes.Point j) (SmallGraphPlanes.Point j) (stageD j) :=
  (SmallGraphPlanes.incidence j).withOrder (stageD j) (stagePlane_order j)

lemma stagePlane_card (j : ℕ) : Fintype.card (SmallGraphPlanes.Point j) = stageQ j :=
  (stagePlane j).point_count

/-- The actual cut-off domain has at least as many labels as plane points. -/
lemma stageQ_le_t {t : ℝ} (ht : 0 < t) (hu : 740 ≤ Real.log t) (j : ℕ)
    (hr : t / (10000 * Real.log t) ≤ stageR j t) : (stageQ j : ℝ) ≤ t := by
  have hq := stageQ_le ht j
  have hy := stageY_le_log ht hu j hr
  have hy0 := one_le_stageY j t
  have hpoly := private_rounding_polynomial hu
  rw [Real.exp_log ht] at hpoly
  have hu0 : 0 ≤ Real.log t := by linarith
  have hq' : (stageQ j : ℝ) ≤ 1029 * (10000 * Real.log t) ^ 2 := by
    apply hq.trans
    gcongr
  norm_num [deviation] at hpoly
  nlinarith

end
end HadwigerConstant.SmallGraphs
