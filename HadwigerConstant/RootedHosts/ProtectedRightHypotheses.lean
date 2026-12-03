import HadwigerConstant.RootedHosts.ProtectedRightFamily
import HadwigerConstant.Graph.SeparationInduce

/-!
# Inheriting both protected-input hypotheses on the far side

A new root-free input is an entire original input in B\A, so the old
adjacency bound applies without loss. A violating inner separation lifts
by adjoining the old near side. Every avoided input is retained whole,
which preserves exactly the same avoided-index count.
-/

set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace HadwigerConstant.RootedHosts
open Graph History
open scoped Classical
universe u
variable {V : Type u} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
variable {k ell Δ : ℕ} {roots : Fin k → V}

lemma InputFamily.hypotheses_on_right (C : InputFamily G roots ell) (hC : C.Hypotheses Δ)
    (T : Separation G) (R : SeparatorRoots T k) (hRoots : rootSet roots ⊆ T.left)
    (hMeet : ∀ i, (C.set i ∩ T.right).Nonempty) :
    (C.on_right T R hRoots hMeet).Hypotheses Δ := by
  let A : Set V := (T.right : Set V)
  let D := C.on_right T R hRoots hMeet
  constructor
  · intro i
    have hSub :
        (Finset.univ.filter fun j => j ≠ i ∧ j ∈ D.freeIndices ∧
          ¬ AdjacentSets (G.induce A) (D.set i : Set A) (D.set j : Set A)) ⊆
        (Finset.univ.filter fun j => j ≠ i ∧ j ∈ C.freeIndices ∧
          ¬ AdjacentSets G (C.set i : Set V) (C.set j : Set V)) := by
      intro j hj
      obtain ⟨_, hji, hjFree, hNoAdj⟩ := Finset.mem_filter.mp hj
      obtain ⟨hJB, _hJconn, hJA⟩ := free_right_input_entire C T R hRoots hMeet j hjFree
      have hjOldFree : j ∈ C.freeIndices := (C.mem_freeIndices j).mpr (hJA.mono_right hRoots)
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_univ _, hji, hjOldFree, ?_⟩
      rintro ⟨x, hx, y, hy, hxy⟩
      have hyB : y ∈ T.right := hJB hy
      have hyNotA : y ∉ T.left := fun h => Finset.disjoint_left.mp hJA hy h
      have hxB : x ∈ T.right := by
        by_contra hxNotB
        exact T.no_cross x ((T.mem_left_or_right x).resolve_right hxNotB) hxNotB y hyB hyNotA hxy
      exact hNoAdj ⟨⟨x, hxB⟩, (mem_liftFinset _ _ _).mpr hx,
        ⟨y, hyB⟩, (mem_liftFinset _ _ _).mpr hy, hxy⟩
    exact (Finset.card_le_card hSub).trans (hC.1 i)
  · intro U hRootU hOrderU
    have hSep : T.separator ⊆ U.left.image Subtype.val := by
      intro v hv
      let v₀ : A := ⟨v, (Finset.mem_inter.mp hv).2⟩
      have hvRoot : v₀ ∈ rootSet R.root := by
        rw [R.rootSet_eq]
        exact (mem_liftFinset _ _ v₀).mpr hv
      exact Finset.mem_image.mpr ⟨v₀, hRootU hvRoot, rfl⟩
    let L := T.liftRight U hSep
    have hRootsL : rootSet roots ⊆ L.left := fun _ hv => Finset.mem_union_left _ (hRoots hv)
    have hOrderL : L.order < k := by rwa [Separation.liftRight_order]
    have hBound := hC.2 L hRootsL hOrderL
    have hSub : (Finset.univ.filter fun i => Disjoint (D.set i) U.left) ⊆
        (Finset.univ.filter fun i => Disjoint (C.set i) L.left) := by
      intro i hi
      have hiAvoid := (Finset.mem_filter.mp hi).2
      have hiFree : i ∈ D.freeIndices := (D.mem_freeIndices i).mpr (hiAvoid.mono_right hRootU)
      obtain ⟨hIB, _hIconn, hIA⟩ := free_right_input_entire C T R hRoots hMeet i hiFree
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_univ _, ?_⟩
      apply Finset.disjoint_left.mpr
      intro v hvC hvL
      rcases Finset.mem_union.mp hvL with hvA | hvU
      · exact Finset.disjoint_left.mp hIA hvC hvA
      · obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hvU
        exact Finset.disjoint_left.mp hiAvoid ((mem_liftFinset _ _ w).mpr hvC) hw
    exact (Finset.card_le_card hSub).trans hBound

assert_no_sorry InputFamily.hypotheses_on_right
#print axioms InputFamily.hypotheses_on_right
end HadwigerConstant.RootedHosts
