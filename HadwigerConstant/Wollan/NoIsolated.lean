import HadwigerConstant.Wollan.Minimality
import HadwigerConstant.Wollan.ContainedTargets
import HadwigerConstant.Graph.IsolatedDeletion

/-!
# No isolated non-root in the exact minimal rooted-target pair

This is the isolated-vertex deletion in Lemma8.8. It works for an
arbitrary fixed target and nonnegative real mass. Both mass conditions,
root names and failure of the rooted-target conclusion are preserved.
-/

set_option autoImplicit false
namespace HadwigerConstant.Wollan
open Graph Knitting
open scoped Classical
universe u v
variable {W : Type v} [Fintype W] {F : SimpleGraph W} {mass : ℝ}

noncomputable def deleteNonrootPair (C : FiniteRootedGraph.{u}) (v : C.Vertex) :
    FiniteRootedGraph.{u} where
  Vertex := {w : C.Vertex // w ≠ v}
  vertexFintype := inferInstance
  vertexDecidableEq := inferInstance
  graph := C.graph.induce {w | w ≠ v}
  roots := C.roots.subtype (fun w => w ≠ v)

theorem IsMinimal.nonroot_has_neighbour {C : FiniteRootedGraph.{u}}
    (h : IsMinimal F mass C) (hmass : 0 ≤ mass) (v : C.Vertex) (hv : v ∉ C.roots) :
    ∃ w, C.graph.Adj v w := by
  by_contra! hiso
  let D := deleteNonrootPair C v
  have hDsize : D.roots.card ≤ Fintype.card W := by
    have heq : D.roots.card = C.roots.card := by
      change (C.roots.subtype (fun w => w ≠ v)).card = C.roots.card
      rw [Finset.card_subtype]
      apply congrArg Finset.card
      exact Finset.filter_eq_self.mpr (fun w hw he => hv (he ▸ hw))
    rw [heq]
    exact h.1.1
  have hDsmall : D.order < C.order := by
    have hc := contractEdge_order (V := C.Vertex) v
    change D.order + 1 = C.order at hc
    omega
  have hDmass : Massed D.graph D.roots mass := h.1.2.1.delete_isolated hmass v hv hiso
  have hgood := IsMinimal.good_of_smaller F mass h D hDsize hDsmall hDmass
  have hroots : (C.roots : Set C.Vertex) ⊆ {w | w ≠ v} :=
    fun w hw he => hv (he ▸ hw)
  have hwithin : TargetGoodWithin C.graph {w | w ≠ v} C.roots F :=
    targetGoodWithin_of_induced hroots hgood
  exact h.1.2.2 hwithin.good

end HadwigerConstant.Wollan
