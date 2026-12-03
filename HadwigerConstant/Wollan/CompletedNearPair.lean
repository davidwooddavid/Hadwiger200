import HadwigerConstant.Wollan.MinimalityConsequences
import HadwigerConstant.Wollan.Rigidity
import HadwigerConstant.Wollan.RigidTransfer
import HadwigerConstant.Knitting.CompletedNearPair

/-!
# The completed near pair in Wollan's strict rigidity case

Completing a small rigid separator keeps the exact strict first mass.
The completed near pair remains bad by the proved target transfer.
Minimality therefore supplies a least inner violation with good far side.
-/

set_option autoImplicit false
namespace HadwigerConstant.Wollan
open Graph Knitting
open scoped Classical
universe u v
variable {W : Type v} [Fintype W] {F : SimpleGraph W} {mass : ℝ}

theorem completedNearPair_not_good (C : FiniteRootedGraph.{u})
    (hC : Counterexample F mass C) (R : Separation C.graph)
    (hrooted : C.roots ⊆ R.left) (hcard : R.order ≤ Fintype.card W) (hrigid : Rigid F R) :
    ¬ TargetGood (completedNearPair C R).graph (completedNearPair C R).roots F := by
  intro hgood
  apply hC.2.2
  have hNear : TargetGoodWithin (cliqueCompletion C.graph R.separator)
      (R.left : Set C.Vertex) C.roots F :=
    targetGoodWithin_of_induced hrooted hgood
  exact targetGood_of_completed_side R.left R.right C.roots hcard (Rigid.within F hrigid) hNear

theorem completedNearPair_first_mass (C : FiniteRootedGraph.{u})
    (hC : Counterexample F mass C) (R : Separation C.graph) (hR : R.Nontrivial)
    (hrooted : C.roots ⊆ R.left) (horder : R.order < C.roots.card) :
    mass * (completedNearPair C R).rootsᶜ.card <
      (rho (completedNearPair C R).graph (completedNearPair C R).rootsᶜ : ℝ) := by
  exact R.first_mass_near_roots C.roots hrooted mass hC.2.1.1
    (hC.2.1.2 R hR hrooted horder) (le_cliqueCompletion C.graph R.separator)

theorem completedNearPair_good_far_violation (C : FiniteRootedGraph.{u})
    (h : IsMinimal F mass C) (R : Separation C.graph) (hR : R.Nontrivial)
    (hrooted : C.roots ⊆ R.left) (horder : R.order < C.roots.card) (hrigid : Rigid F R) :
    ∃ T : Separation (completedNearPair C R).graph,
      ViolatesMass (completedNearPair C R).graph (completedNearPair C R).roots mass T ∧
      TargetGood ((completedNearPair C R).graph.induce
        (T.right : Set (completedNearPair C R).Vertex))
        (T.separator.subtype (fun v => v ∈ (T.right : Set (completedNearPair C R).Vertex))) F := by
  let D := completedNearPair C R
  have hDsize : D.roots.card ≤ Fintype.card W := by
    rw [completedNearPair_roots_card C R hrooted]
    exact h.1.1
  have hDsmall : D.order < C.order := by
    rw [completedNearPair_order]
    exact R.flip.right_card_lt ⟨hR.2, hR.1⟩
  have hRcard : R.order ≤ Fintype.card W := horder.le.trans h.1.1
  obtain ⟨T, hT, hTmin⟩ := exists_minimal_mass_violation D.roots mass
    (violation_of_smaller_bad_pair C h D hDsize hDsmall
      (completedNearPair_not_good C h.1 R hrooted hRcard hrigid)
      (completedNearPair_first_mass C h.1 R hR hrooted horder))
  exact ⟨T, hT, good_far_side_of_minimal_violation C h D hDsize hDsmall.le T hT hTmin⟩

end HadwigerConstant.Wollan
