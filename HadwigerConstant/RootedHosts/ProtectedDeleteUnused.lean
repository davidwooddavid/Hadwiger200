import HadwigerConstant.RootedHosts.ProtectedInduceRelations
import HadwigerConstant.RootedHosts.ProtectedInducedLift
import HadwigerConstant.RootedHosts.ProtectedMinimality
import HadwigerConstant.Graph.IsolatedDeletion

/-! # Removing an isolated vertex outside every input and every root -/

set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace HadwigerConstant.RootedHosts
open Graph History
open scoped Classical
universe u
variable {V : Type u} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
variable {k ell Δ : ℕ} {roots : Fin k → V}

lemma InputFamily.hypotheses_delete_unused (C : InputFamily G roots ell) (hHyp : C.Hypotheses Δ)
    (v : V) (hiso : ∀ w, ¬ G.Adj v w) (hR : ∀ i, roots i ≠ v)
    (hC : ∀ i, (C.set i : Set V) ⊆ {w | w ≠ v}) :
    (C.induce {w | w ≠ v} hR hC).Hypotheses Δ := by
  let A : Set V := {w | w ≠ v}
  have hRA : ∀ i, roots i ∈ A := hR
  have hCA : ∀ i, (C.set i : Set V) ⊆ A := hC
  let D := C.induce A hRA hCA
  constructor
  · intro i
    have hFilter : (Finset.univ.filter fun j => j ≠ i ∧ j ∈ D.freeIndices ∧
        ¬ AdjacentSets (G.induce A) (D.set i : Set A) (D.set j : Set A)) =
        (Finset.univ.filter fun j => j ≠ i ∧ j ∈ C.freeIndices ∧
        ¬ AdjacentSets G (C.set i : Set V) (C.set j : Set V)) := by
      ext j
      rw [show D.freeIndices = C.freeIndices from C.induce_freeIndices A hRA hCA]
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      change (j ≠ i ∧ j ∈ C.freeIndices ∧ ¬ AdjacentSets (G.induce A)
        (liftFinset A (C.set i) : Set A) (liftFinset A (C.set j) : Set A)) ↔ _
      rw [adjacent_lift_iff A (C.set i) (C.set j) (hC i) (hC j)]
    rw [hFilter]
    exact hHyp.1 i
  · intro T hRoots hOrder
    let L := T.addIsolated v hiso
    have hRootsL : rootSet roots ⊆ L.left := by
      intro w hw
      obtain ⟨i, hi⟩ := (mem_rootSet roots w).mp hw
      have hRootLocal : restrictRoots roots A hR i ∈ rootSet (restrictRoots roots A hR) :=
        (mem_rootSet _ _).mpr ⟨i, rfl⟩
      exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨restrictRoots roots A hR i, hRoots hRootLocal, hi⟩)
    have hOrderL : L.order < k := by rwa [Separation.addIsolated_order]
    have hBound := hHyp.2 L hRootsL hOrderL
    have hFilter : (Finset.univ.filter fun i => Disjoint (C.set i) L.left) =
        (Finset.univ.filter fun i => Disjoint (D.set i) T.left) := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro hd
        apply Finset.disjoint_left.mpr
        intro w hwC hwT
        exact Finset.disjoint_left.mp hd ((mem_liftFinset A (C.set i) w).mp hwC)
          (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨w, hwT, rfl⟩))
      · intro hd
        apply Finset.disjoint_left.mpr
        intro w hwC hwL
        rcases Finset.mem_union.mp hwL with hwT | hwv
        · obtain ⟨w₀, hw₀, rfl⟩ := Finset.mem_image.mp hwT
          exact Finset.disjoint_left.mp hd ((mem_liftFinset A (C.set i) w₀).mpr hwC) hw₀
        · exact hC i hwC (Finset.mem_singleton.mp hwv)
    rwa [hFilter] at hBound

assert_no_sorry InputFamily.hypotheses_delete_unused
#print axioms InputFamily.hypotheses_delete_unused
end HadwigerConstant.RootedHosts
