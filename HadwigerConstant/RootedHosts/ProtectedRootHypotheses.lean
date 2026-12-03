import HadwigerConstant.RootedHosts.ProtectedRootEdges
import HadwigerConstant.Graph.Density

/-! # Full hypothesis preservation when root-root edges are deleted -/

set_option autoImplicit false
namespace HadwigerConstant.RootedHosts
open Graph
open scoped Classical
universe u
variable {V : Type u} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {k ell Δ : ℕ} {roots : Fin k → V}

noncomputable def restoreRootSeparation {R : Finset V} (T : Separation (clearRootEdges G R))
    (hR : R ⊆ T.left) : Separation G where
  left := T.left
  right := T.right
  cover := T.cover
  no_cross := by
    intro x hx hxr y hy hyl hxy
    apply T.no_cross x hx hxr y hy hyl
    exact ⟨hxy, fun hBoth => hyl (hR hBoth.2)⟩

theorem InputFamily.hypotheses_clear_root_edges (C : InputFamily G roots ell)
    (hC : C.Hypotheses Δ) : C.clear_root_edges.Hypotheses Δ := by
  constructor
  · intro i
    have hSubset :
        (Finset.univ.filter fun j => j ≠ i ∧ j ∈ C.clear_root_edges.freeIndices ∧
          ¬ AdjacentSets (clearRootEdges G (rootSet roots)) (C.set i : Set V) (C.set j : Set V)) ⊆
        (Finset.univ.filter fun j => j ≠ i ∧ j ∈ C.freeIndices ∧
          ¬ AdjacentSets G (C.set i : Set V) (C.set j : Set V)) := by
      intro j hj
      obtain ⟨_, hne, hjFree, hNot⟩ := Finset.mem_filter.mp hj
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_univ _, hne, hjFree, ?_⟩
      rintro ⟨x, hx, y, hy, hxy⟩
      apply hNot
      refine ⟨x, hx, y, hy, hxy, ?_⟩
      intro hBoth
      exact Finset.disjoint_left.mp ((C.mem_freeIndices j).mp hjFree) hy hBoth.2
    exact (Finset.card_le_card hSubset).trans (hC.1 i)
  · intro T hR hOrder
    exact hC.2 (restoreRootSeparation T hR) hR hOrder

omit [DecidableEq V] in
/-- Any deleted root edge makes the graph strictly smaller in the
second, edge-count criterion of the minimal-counterexample choice. -/
theorem clearRootEdges_edgeCount_lt (R : Finset V) {x y : V}
    (hxy : G.Adj x y) (hx : x ∈ R) (hy : y ∈ R) :
    edgeCount (clearRootEdges G R) < edgeCount G := by
  have hSub : (clearRootEdges G R).edgeFinset ⊆ G.edgeFinset :=
    SimpleGraph.edgeFinset_mono (clearRootEdges_le R)
  have hMem : s(x, y) ∈ G.edgeFinset := SimpleGraph.mem_edgeFinset.mpr hxy
  have hNot : s(x, y) ∉ (clearRootEdges G R).edgeFinset := by
    intro h
    exact (SimpleGraph.mem_edgeFinset.mp h).2 ⟨hx, hy⟩
  exact Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hSub, fun h => hNot (h ▸ hMem)⟩)

assert_no_sorry restoreRootSeparation
assert_no_sorry InputFamily.hypotheses_clear_root_edges
assert_no_sorry clearRootEdges_edgeCount_lt
#print axioms InputFamily.hypotheses_clear_root_edges
end HadwigerConstant.RootedHosts
