import HadwigerConstant.RootedHosts.ProtectedNearIndexing
import HadwigerConstant.RootedHosts.ProtectedPathLift
import HadwigerConstant.RootedHosts.ProtectedNoIsolated

/-!
# The tight-separation claim in paper10.1

The far-side counterexample reduction uses the actual induced inputs,
clears its new root edges, and attaches an output along the actual
minimum near-side paths. Only the trivial order-k rooted split remains.
-/

set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace HadwigerConstant.RootedHosts
open Graph History Paths
open scoped Classical
universe u
variable {k ell Δ : ℕ}

namespace ProtectedInstance

/-- The exact tight-cut claim used when lifting a separator after a
single-edge contraction. Its minimality premise is supplied by the
already checked order-then-edge counterexample selection. -/
theorem tight_separation (C : ProtectedInstance.{u} k ell) (hC : C.Counterexample Δ)
    (hMin : ∀ D : ProtectedInstance.{u} k ell, D.Counterexample Δ → C.order ≤ D.order)
    (T : Separation C.graph) (hRoots : rootSet C.roots ⊆ T.left) (hOrder : T.order = k)
    (hAvoid : Δ < (Finset.univ.filter fun i => Disjoint (C.inputs.set i) T.left).card) :
    T.left = rootSet C.roots ∧ T.right = Finset.univ := by
  have hRight : T.right = Finset.univ := by
    by_contra hNot
    let B : Set C.Vertex := (T.right : Set C.Vertex)
    let R := separatorRoots T hOrder
    have hMeet : ∀ i, (C.inputs.set i ∩ T.right).Nonempty :=
      C.inputs.meets_right hC.1 T hRoots hAvoid
    let E := C.inputs.on_right T R hRoots hMeet
    have hEHyp : E.Hypotheses Δ := C.inputs.hypotheses_on_right hC.1 T R hRoots hMeet
    let D : ProtectedInstance.{u} k ell :=
      { Vertex := B
        fintype := inferInstance
        decEq := inferInstance
        graph := clearRootEdges (C.graph.induce B) (rootSet R.root)
        roots := R.root
        roots_injective := R.injective
        inputs := E.clear_root_edges }
    have hDHyp : D.inputs.Hypotheses Δ := E.hypotheses_clear_root_edges hEHyp
    have hLess : D.order < C.order := by
      change Fintype.card B < Fintype.card C.Vertex
      have hcard : Fintype.card B = T.right.card := Fintype.card_coe _
      rw [hcard]
      exact Finset.card_lt_card (Finset.ssubset_univ_iff.mpr hNot)
    have hOut : Nonempty (ProtectedOutput (G := D.graph) D.roots D.inputs.set Δ (ell - 3*k/2)) := by
      by_contra hn
      exact (not_le_of_gt hLess) (hMin D ⟨hDHyp, hn⟩)
    obtain ⟨O₀⟩ := hOut
    let O : ProtectedOutput (G := C.graph.induce B) R.root E.set Δ (ell - 3*k/2) :=
      O₀.mono_edges (clearRootEdges_le (rootSet R.root))
    have hWhole (h : Fin (ell - 3*k/2)) : (C.inputs.set (O.source h) : Set C.Vertex) ⊆ B := by
      have hFree : O.source h ∈ E.freeIndices := (E.mem_freeIndices _).mpr (O.avoids_roots h)
      exact (free_right_input_entire C.inputs T R hRoots hMeet _ hFree).1
    have hAvoidRoots (h : Fin (ell - 3*k/2)) :
        Disjoint (C.inputs.set (O.source h)) (rootSet C.roots) := by
      have hFree : O.source h ∈ E.freeIndices := (E.mem_freeIndices _).mpr (O.avoids_roots h)
      exact (free_right_input_entire C.inputs T R hRoots hMeet _ hFree).2.2.mono_right hRoots
    obtain ⟨path, π, hstart, hfinish, hstrict, hd⟩ :=
      C.inputs.exists_indexed_near_paths hC.1 T R hRoots hAvoid
    exact hC.2 ⟨O.attach_paths path π hstart hfinish hstrict hd hWhole hAvoidRoots⟩
  refine ⟨?_, hRight⟩
  have hLeftCard : T.left.card = k := by
    have h : T.separator = T.left := by simp only [Separation.separator, hRight, Finset.inter_univ]
    rw [Separation.order, h] at hOrder
    exact hOrder
  exact (Finset.eq_of_subset_of_card_le hRoots (by rw [hLeftCard, rootSet_card _ C.roots_injective])).symm

assert_no_sorry tight_separation
#print axioms tight_separation
end ProtectedInstance
end HadwigerConstant.RootedHosts
