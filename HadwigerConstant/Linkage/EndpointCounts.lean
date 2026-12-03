import HadwigerConstant.Linkage.ExceptionalThree

/-! # The unresolved-endpoint incidence count in TW Claim4.3 -/

set_option autoImplicit false
namespace HadwigerConstant.Linkage.ThomasWollan.Partial
open Graph Paths
open scoped Classical
universe u
variable {V : Type u} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {k bound : ℕ}
variable {ends : Fin k → Bool → V} {L : Partial G ends bound}

noncomputable def endpointCommon (L : Partial G ends bound) (i j : Fin k) : Finset V :=
  (G.neighborFinset (ends i false) ∩ G.neighborFinset (ends i true)) ∩ L.branch j

lemma IsMinimum.nonexceptional_common_le_two (hL : L.IsMinimum) (hbound : 2 ≤ bound)
    (hinj : Function.Injective (Function.uncurry ends)) (i : Fin k) (hi : L.route i = none)
    (j : Fin k) (hj : j ∉ L.exceptionalThree i) : (L.endpointCommon i j).card ≤ 2 := by
  by_cases hsmall : (L.branch j).card ≤ 2
  · exact (Finset.card_le_card Finset.inter_subset_right).trans hsmall
  · by_cases hthree : (L.branch j).card = 3
    · by_contra hcount
      have hfull : L.endpointCommon i j = L.branch j :=
        Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by omega)
      apply hj
      apply (L.mem_exceptionalThree i j).mpr
      refine ⟨hthree, ?_⟩
      intro u hu
      have hmem : u ∈ L.endpointCommon i j := hfull.symm ▸ hu
      obtain ⟨huN, _⟩ := Finset.mem_inter.mp hmem
      exact ⟨(G.mem_neighborFinset _ _).mp (Finset.mem_inter.mp huN).1,
        (G.mem_neighborFinset _ _).mp (Finset.mem_inter.mp huN).2⟩
    · have hcard : 4 ≤ (L.branch j).card := by omega
      obtain ⟨p, hp⟩ : ∃ p, L.route j = some p := by
        cases hp : L.route j with
        | none =>
          have hle : (L.branch j).card ≤ 2 := by
            simp only [branch, hp, routeSupport]
            exact (Finset.card_insert_le _ _).trans (by simp)
          omega
        | some p => exact ⟨p, rfl⟩
      have hij : i ≠ j := by intro heq; subst j; rw [hi] at hp; cases hp
      have hends : ends i false ≠ ends i true := by
        intro heq
        have hb : false = true := congrArg Prod.snd (@hinj (i, false) (i, true) heq)
        cases hb
      have hsub : L.endpointCommon i j ⊆ {ends j false, ends j true} := by
        intro u hu
        obtain ⟨huN, huB⟩ := Finset.mem_inter.mp hu
        by_cases hus : u = ends j false
        · simp [hus]
        by_cases hut : u = ends j true
        · simp [hut]
        have hcommon : G.Adj (ends i false) u ∧ G.Adj (ends i true) u :=
          ⟨(G.mem_neighborFinset _ _).mp (Finset.mem_inter.mp huN).1,
            (G.mem_neighborFinset _ _).mp (Finset.mem_inter.mp huN).2⟩
        exact (hL.no_internal_common_long hbound i j hij hi p hp hends hcard u huB hus hut hcommon).elim
      exact (Finset.card_le_card hsub).trans ((Finset.card_insert_le _ _).trans (by simp))

lemma IsMinimum.endpoint_count_on_pair (hL : L.IsMinimum) (hbound : 2 ≤ bound)
    (hinj : Function.Injective (Function.uncurry ends)) (i : Fin k) (hi : L.route i = none) (j : Fin k) :
    (G.neighborFinset (ends i false) ∩ L.branch j).card +
        (G.neighborFinset (ends i true) ∩ L.branch j).card ≤
      (L.branch j).card + 2 + if j ∈ L.exceptionalThree i then 1 else 0 := by
  let A := G.neighborFinset (ends i false) ∩ L.branch j
  let B := G.neighborFinset (ends i true) ∩ L.branch j
  have hU : (A ∪ B).card ≤ (L.branch j).card := Finset.card_le_card
    (Finset.union_subset Finset.inter_subset_right Finset.inter_subset_right)
  have hI : A ∩ B = L.endpointCommon i j := by
    ext u
    simp only [A, B, endpointCommon, Finset.mem_inter]
    tauto
  have hsum := Finset.card_inter_add_card_union A B
  rw [hI] at hsum
  by_cases hj : j ∈ L.exceptionalThree i
  · have hC : (L.endpointCommon i j).card ≤ 3 :=
      (Finset.card_le_card Finset.inter_subset_right).trans_eq ((L.mem_exceptionalThree i j).mp hj).1
    simp only [if_pos hj]
    change A.card + B.card ≤ _
    omega
  · have hC := hL.nonexceptional_common_le_two hbound hinj i hi j hj
    simp only [if_neg hj]
    change A.card + B.card ≤ _
    omega

lemma IsMinimum.endpoint_count_self (hL : L.IsMinimum) (hbound : 2 ≤ bound)
    (i : Fin k) (hi : L.route i = none) (v : V) (hv : v ∉ L.vertices) :
    (G.neighborFinset (ends i false) ∩ L.branch i).card +
      (G.neighborFinset (ends i true) ∩ L.branch i).card = 0 := by
  have hnot := hL.unresolved_nonadjacent hbound i hi v hv
  have hnotrev : ¬ G.Adj (ends i true) (ends i false) := fun h => hnot h.symm
  have hA : G.neighborFinset (ends i false) ∩ L.branch i = ∅ := by
    ext u
    simp only [branch, hi, routeSupport, Finset.mem_inter, SimpleGraph.mem_neighborFinset,
      Finset.mem_insert, Finset.mem_singleton, Finset.notMem_empty, iff_false]
    rintro ⟨ha, rfl | rfl⟩
    · exact G.loopless.irrefl _ ha
    · exact hnot ha
  have hB : G.neighborFinset (ends i true) ∩ L.branch i = ∅ := by
    ext u
    simp only [branch, hi, routeSupport, Finset.mem_inter, SimpleGraph.mem_neighborFinset,
      Finset.mem_insert, Finset.mem_singleton, Finset.notMem_empty, iff_false]
    rintro ⟨ha, rfl | rfl⟩
    · exact hnotrev ha
    · exact G.loopless.irrefl _ ha
  rw [hA, hB]
  simp

end HadwigerConstant.Linkage.ThomasWollan.Partial
