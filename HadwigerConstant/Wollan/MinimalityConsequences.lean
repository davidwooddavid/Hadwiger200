import HadwigerConstant.Wollan.Minimality
import HadwigerConstant.Graph.MassedExtraction
import HadwigerConstant.Knitting.MinimalityConsequences

/-!
# Exact real-mass consequences of rooted-target minimality

Wollan's rigidity and contraction proofs choose a least violating far
side. Both its mass conditions and its goodness are obtained here from
the original two-stage minimum, for the same target and real mass.
-/

set_option autoImplicit false
namespace HadwigerConstant.Wollan
open Graph Knitting
open scoped Classical
universe u v
variable {W : Type v} [Fintype W] {F : SimpleGraph W} {mass : ℝ}

theorem violation_of_smaller_bad_pair (C : FiniteRootedGraph.{u}) (h : IsMinimal F mass C)
    (D : FiniteRootedGraph.{u}) (hsize : D.roots.card ≤ Fintype.card W) (hsmall : D.order < C.order)
    (hbad : ¬ TargetGood D.graph D.roots F)
    (hfirst : mass * D.rootsᶜ.card < (rho D.graph D.rootsᶜ : ℝ)) :
    ∃ T : Separation D.graph, ViolatesMass D.graph D.roots mass T := by
  apply exists_violation_of_not_massed D.roots mass hfirst
  intro hmass
  exact hbad (IsMinimal.good_of_smaller F mass h D hsize hsmall hmass)

theorem good_far_side_of_minimal_violation (C : FiniteRootedGraph.{u}) (h : IsMinimal F mass C)
    (D : FiniteRootedGraph.{u}) (hsize : D.roots.card ≤ Fintype.card W) (horder : D.order ≤ C.order)
    (T : Separation D.graph) (hT : ViolatesMass D.graph D.roots mass T)
    (hTmin : ∀ U : Separation D.graph, ViolatesMass D.graph D.roots mass U →
      T.right.card ≤ U.right.card) :
    TargetGood (D.graph.induce (T.right : Set D.Vertex))
      (T.separator.subtype (fun v => v ∈ (T.right : Set D.Vertex))) F := by
  let E := D.induced T.right T.separator
  have hEsize : E.roots.card ≤ Fintype.card W := by
    change (T.separator.subtype (fun v => v ∈ (T.right : Set D.Vertex))).card ≤ Fintype.card W
    rw [T.boundary_subtype_card]
    exact hT.2.2.1.le.trans hsize
  have hEsmall : E.order < C.order := by
    rw [FiniteRootedGraph.induced_order]
    exact (T.right_card_lt hT.1).trans_le horder
  exact IsMinimal.good_of_smaller F mass h E hEsize hEsmall
    (massed_of_minimal_violation D.roots mass T hT hTmin)

end HadwigerConstant.Wollan
