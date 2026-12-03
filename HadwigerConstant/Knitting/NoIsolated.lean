import HadwigerConstant.Knitting.MinimalCounterexample
import HadwigerConstant.Knitting.InducedGood
import HadwigerConstant.Graph.IsolatedDeletion

/-!
# No isolated non-root in the minimal massed counterexample

This is the literal isolated-vertex deletion argument in Section4.
Deleting the vertex preserves both mass conditions and badness, retains
every root, and strictly lowers graph order.
-/

set_option autoImplicit false
namespace HadwigerConstant.Knitting

open Graph
open scoped Classical
universe u

noncomputable def deleteVertexPair (C : FiniteRootedGraph.{u}) (v : C.Vertex) :
    FiniteRootedGraph.{u} where
  Vertex := {w : C.Vertex // w ≠ v}
  vertexFintype := inferInstance
  vertexDecidableEq := inferInstance
  graph := C.graph.induce {w | w ≠ v}
  roots := C.roots.subtype (fun w => w ≠ v)

/-- An isolated non-root would give the smaller bad massed pair excluded
by the paper's first minimality criterion. -/
theorem no_isolated_nonroot {m a s : ℕ} (C : FiniteRootedGraph.{u})
    (hC : MassedCounterexample m a s C)
    (hmin : ∀ D : FiniteRootedGraph.{u}, MassedCounterexample m a s D → C.order ≤ D.order)
    (hs : 1 ≤ s) (v : C.Vertex) (hv : v ∉ C.roots) :
    ¬ (∀ w, ¬ C.graph.Adj v w) := by
  intro hiso
  let D := deleteVertexPair C v
  have hDsize : D.roots.card ≤ m := by
    change (C.roots.subtype (fun w => w ≠ v)).card ≤ m
    rw [contraction_roots_card C.roots hv]
    exact hC.1
  have hDmass : Massed D.graph D.roots (massCoefficient m a s : ℝ) :=
    hC.2.1.delete_isolated (Nat.cast_nonneg _) v hv hiso
  have hDbad : ¬ Good D.graph D.roots a s := by
    intro hgood
    have hsub : (C.roots : Set C.Vertex) ⊆ {w | w ≠ v} :=
      fun w hw heq => hv (heq ▸ hw)
    exact hC.2.2 (goodWithin_of_induced C.roots hsub hs hgood).good
  have hDsmall : D.order < C.order := by
    have hcard := contractEdge_order v
    change D.order + 1 = C.order at hcard
    omega
  exact not_lt_of_ge (hmin D ⟨hDsize, hDmass, hDbad⟩) hDsmall

/-- Thus every non-root has an actual neighbour, so the edge-local
common-neighbour and degree inequalities apply to all non-roots. -/
theorem nonroot_has_neighbour {m a s : ℕ} (C : FiniteRootedGraph.{u})
    (hC : MassedCounterexample m a s C)
    (hmin : ∀ D : FiniteRootedGraph.{u}, MassedCounterexample m a s D → C.order ≤ D.order)
    (hs : 1 ≤ s) (v : C.Vertex) (hv : v ∉ C.roots) :
    ∃ w, C.graph.Adj v w := by
  by_contra hn
  push Not at hn
  exact no_isolated_nonroot C hC hmin hs v hv hn

end HadwigerConstant.Knitting
