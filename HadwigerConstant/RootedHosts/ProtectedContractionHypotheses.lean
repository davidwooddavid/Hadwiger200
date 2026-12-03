import HadwigerConstant.RootedHosts.ProtectedContractionSets

/-!
# Preserving both input hypotheses under a permitted edge contraction

A root-free contracted input was root-free before contraction. Every
required original adjacency survives because distinct input images are
disjoint. A violating contracted separation lifts with at most one
extra vertex, and the tight-cut claim excludes the equality case.
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000
namespace HadwigerConstant.RootedHosts
open Graph
open scoped Classical
universe u
variable {V : Type u} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
variable {k ell Δ : ℕ} {roots : Fin k → V}

lemma InputFamily.contract_free_old (C : InputFamily G roots ell) {u v : V}
    (huv : G.Adj u v) (hNoMerge : ∀ i j, u ∈ C.set i → v ∈ C.set j → i = j)
    (i : Fin ell) (hi : i ∈ (C.contract huv hNoMerge).freeIndices) : i ∈ C.freeIndices := by
  apply (C.mem_freeIndices i).mpr
  apply Finset.disjoint_left.mpr
  intro x hx hxR
  have hd := ((C.contract huv hNoMerge).mem_freeIndices i).mp hi
  apply Finset.disjoint_left.mp hd (Finset.mem_image.mpr ⟨x, hx, rfl⟩)
  rw [rootSet_image]
  exact Finset.mem_image.mpr ⟨x, hxR, rfl⟩

lemma InputFamily.contract_adjacency (C : InputFamily G roots ell) {u v : V}
    (huv : G.Adj u v) (hNoMerge : ∀ i j, u ∈ C.set i → v ∈ C.set j → i = j)
    {i j : Fin ell} (hij : i ≠ j)
    (h : AdjacentSets G (C.set i : Set V) (C.set j : Set V)) :
    AdjacentSets (contractEdge G u v) ((C.contract huv hNoMerge).set i : Set _)
      ((C.contract huv hNoMerge).set j : Set _) := by
  obtain ⟨x, hx, y, hy, hxy⟩ := h
  have hxI : contractionMap u v huv.ne x ∈ (C.contract huv hNoMerge).set i :=
    Finset.mem_image.mpr ⟨x, hx, rfl⟩
  have hyJ : contractionMap u v huv.ne y ∈ (C.contract huv hNoMerge).set j :=
    Finset.mem_image.mpr ⟨y, hy, rfl⟩
  rcases contractionMap_adj_or_eq huv hxy with he | he
  · exact (Finset.disjoint_left.mp ((C.contract huv hNoMerge).disjoint hij) hxI (he ▸ hyJ)).elim
  · exact ⟨_, hxI, _, hyJ, he⟩

lemma InputFamily.hypotheses_contract (C : InputFamily G roots ell) (hC : C.Hypotheses Δ)
    {u v : V} (huv : G.Adj u v)
    (hNoMerge : ∀ i j, u ∈ C.set i → v ∈ C.set j → i = j)
    (hTight : ∀ L : Separation G, rootSet roots ⊆ L.left → L.order = k →
      Δ < (Finset.univ.filter fun i => Disjoint (C.set i) L.left).card → L.left = rootSet roots)
    (hIndependent : ∀ x ∈ rootSet roots, ∀ y ∈ rootSet roots, ¬ G.Adj x y) :
    (C.contract huv hNoMerge).Hypotheses Δ := by
  let D := C.contract huv hNoMerge
  constructor
  · intro i
    have hSub : (Finset.univ.filter fun j => j ≠ i ∧ j ∈ D.freeIndices ∧
        ¬ AdjacentSets (contractEdge G u v) (D.set i : Set _) (D.set j : Set _)) ⊆
        (Finset.univ.filter fun j => j ≠ i ∧ j ∈ C.freeIndices ∧
          ¬ AdjacentSets G (C.set i : Set V) (C.set j : Set V)) := by
      intro j hj
      obtain ⟨_, hji, hFree, hNoAdj⟩ := Finset.mem_filter.mp hj
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hji,
        C.contract_free_old huv hNoMerge j hFree,
        fun h => hNoAdj (C.contract_adjacency huv hNoMerge hji.symm h)⟩
    exact (Finset.card_le_card hSub).trans (hC.1 i)
  · intro T hRoots hSmall
    by_contra hn
    have hAvoidNew : Δ < (Finset.univ.filter fun i => Disjoint (D.set i) T.left).card := Nat.lt_of_not_ge hn
    let L := liftContractionSeparation huv T
    have hRootsL : rootSet roots ⊆ L.left := by
      intro x hx
      apply (mem_expandContractSet u v huv.ne T.left x).mpr
      apply hRoots
      rw [rootSet_image]
      exact Finset.mem_image.mpr ⟨x, hx, rfl⟩
    have hSub : (Finset.univ.filter fun i => Disjoint (D.set i) T.left) ⊆
        (Finset.univ.filter fun i => Disjoint (C.set i) L.left) := by
      intro i hi
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_univ _, Finset.disjoint_left.mpr ?_⟩
      intro x hx hxL
      exact Finset.disjoint_left.mp (Finset.mem_filter.mp hi).2
        (Finset.mem_image.mpr ⟨x, hx, rfl⟩) ((mem_expandContractSet _ _ _ _ _).mp hxL)
    have hAvoidOld : Δ < (Finset.univ.filter fun i => Disjoint (C.set i) L.left).card :=
      hAvoidNew.trans_le (Finset.card_le_card hSub)
    have hLiftOrder := liftContractionSeparation_order huv T
    by_cases hz : (⟨u, huv.ne⟩ : {w : V // w ≠ v}) ∈ T.separator
    · have hEq : L.order = T.order + 1 := by simpa only [if_pos hz] using hLiftOrder
      by_cases hLsmall : L.order < k
      · exact not_lt_of_ge (hC.2 L hRootsL hLsmall) hAvoidOld
      · have hLk : L.order = k := by omega
        have hLeft := hTight L hRootsL hLk hAvoidOld
        have huL : u ∈ L.left := by
          apply (mem_expandContractSet _ _ _ _ _).mpr
          simpa only [contractionMap_of_ne u v huv.ne huv.ne] using (Finset.mem_inter.mp hz).1
        have hvL : v ∈ L.left := by
          apply (mem_expandContractSet _ _ _ _ _).mpr
          simpa only [contractionMap_at_deleted] using (Finset.mem_inter.mp hz).1
        exact hIndependent u (hLeft ▸ huL) v (hLeft ▸ hvL) huv
    · have hEq : L.order = T.order := by simpa only [if_neg hz, Nat.add_zero] using hLiftOrder
      exact not_lt_of_ge (hC.2 L hRootsL (hEq.trans_lt hSmall)) hAvoidOld

assert_no_sorry InputFamily.contract_free_old
assert_no_sorry InputFamily.contract_adjacency
assert_no_sorry InputFamily.hypotheses_contract
#print axioms InputFamily.hypotheses_contract
end HadwigerConstant.RootedHosts
