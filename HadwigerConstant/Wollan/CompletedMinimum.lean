import HadwigerConstant.Wollan.RootCompletion
import HadwigerConstant.Wollan.Minimality

/-!
# The minimum pair after the explicit root-edge completion

This constructs the root-edge maximum normal form used by Thomas--Wollan
for a fixed failed assignment. Graph order, nonroot incident mass and
both original minima stay unchanged.
-/

set_option autoImplicit false
namespace HadwigerConstant.Wollan
open Graph Knitting
open scoped Classical
universe u v
variable {W : Type v} [Fintype W] {F : SimpleGraph W} {mass : ℝ}

theorem Counterexample.exists_bad_assignment {C : FiniteRootedGraph.{u}}
    (h : Counterexample F mass C) : ∃ pi : C.roots ↪ W, ¬ RootedTargetModel C.graph C.roots F pi := by
  have hb := h.2.2
  change ¬ ∀ pi : C.roots ↪ W, RootedTargetModel C.graph C.roots F pi at hb
  exact not_forall.mp hb

noncomputable def completedMinimumPair (C : FiniteRootedGraph.{u}) (F : SimpleGraph W)
    (pi : C.roots ↪ W) : FiniteRootedGraph.{u} :=
  { C with graph := rootNonedgeCompletion C.graph F pi }

theorem completedMinimumPair_rho (C : FiniteRootedGraph.{u}) (pi : C.roots ↪ W) :
    (completedMinimumPair C F pi).nonrootEdges = C.nonrootEdges := by
  symm
  exact rho_eq_of_root_addition C.roots C.rootsᶜ
    (Finset.disjoint_left.mpr (fun _ hx hx' => (Finset.mem_compl.mp hx) hx')) (le_rootNonedgeCompletion pi)
    (rootNonedgeCompletion_root_addition pi)

theorem IsMinimal.complete_nonrequired_roots {C : FiniteRootedGraph.{u}}
    (h : IsMinimal F mass C) (pi : C.roots ↪ W) (hbad : ¬ RootedTargetModel C.graph C.roots F pi) :
    IsMinimal F mass (completedMinimumPair C F pi) := by
  let D := completedMinimumPair C F pi
  have hRho : D.nonrootEdges = C.nonrootEdges := completedMinimumPair_rho C pi
  have hCounter : Counterexample F mass D := by
    refine ⟨h.1.1, ?_, ?_⟩
    · exact h.1.2.1.root_addition (le_rootNonedgeCompletion pi)
        (rootNonedgeCompletion_root_addition pi)
    · intro hgood
      exact hbad (rootedTargetModel_of_rootNonedgeCompletion pi (hgood pi))
  refine ⟨hCounter, ?_, ?_⟩
  · intro E hE
    exact h.2.1 E hE
  · intro E hE hOrder
    rw [hRho]
    exact h.2.2 E hE hOrder

end HadwigerConstant.Wollan
