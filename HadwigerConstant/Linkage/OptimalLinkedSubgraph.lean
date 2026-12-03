import HadwigerConstant.Linkage.ExtremalDisjoint
import HadwigerConstant.Linkage.SmallClosure
import HadwigerConstant.Combinatorics.DisjointCounts

/-! # The actual final disjoint-set contradiction in TW Theorem1.6 -/

set_option autoImplicit false
namespace HadwigerConstant.Linkage.ThomasWollan.Partial
open Graph Paths
open scoped Classical
universe u
variable {V : Type u} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {k bound : ℕ}
variable {ends : Fin k → Bool → V} {L : Partial G ends bound} {i : Fin k}

/-- The complete optimal-linkage portion of source Theorem1.6, from
Claims4.11--4.20 and the literal six-set count. The source's degree
criterion is explicit. Existence of this optimal linkage is not assumed
by the final theorem until Claim4.10 has been established. -/
theorem IsOptimal.exists_linked_induced (hL : L.IsOptimal i)
    (hcriterion : DegreeLinkedStatement.{u}) (hk : 2 ≤ k)
    (hsmall : (L.side i false).card ≤ (L.side i true).card)
    (hupper : bound ≤ 5) (hbound : 5 ≤ bound)
    (hinj : Function.Injective (Function.uncurry ends))
    (horder : Fintype.card V ≤ 10 * k) (hdegree : ∀ v, 5 * k ≤ G.degree v) :
    ∃ A : Finset V, Linked (G.induce (A : Set V)) k := by
  let S := L.sideClosure i false
  rcases hL.closure_large_or_linked hcriterion hk hbound hinj horder hdegree false hsmall with hSLarge | hSLinked
  · change 4 * k ≤ S.card at hSLarge
    obtain ⟨E⟩ := exists_extremal_owners hL hbound hinj horder hdegree
    let R := E.region
    let A := E.protectedSet
    let X := Graph.pairEnds ends
    have hRsub : R ⊆ L.sideClosure i true := E.region_subset_T_closure hbound hinj horder hdegree
    have hAsub : A ⊆ L.sideClosure i true := E.protected_subset_T_closure hbound hinj horder hdegree
    have hclosures := (hL.minimum.side_closures_disjoint_anticomplete hL.unresolved hbound hinj horder hdegree).1
    have hSR : Disjoint S R := hclosures.mono_right hRsub
    have hSA : Disjoint S A := hclosures.mono_right hAsub
    have hSX : Disjoint S X := L.sideClosure_disjoint_ends i false
    have hRA : Disjoint R A := E.second.restrictedClosure_disjoint_protected i E.protectedSet
    have hRX : Disjoint R X := (L.sideClosure_disjoint_ends i true).mono_left hRsub
    have hAX : Disjoint A X := (L.sideClosure_disjoint_ends i true).mono_left hAsub
    have hAc : A.card = 2 := by
      change ({E.firstVertex, E.secondVertex} : Finset V).card = 2
      simp only [Finset.card_pair (fun h => E.vertices_ne h.symm)]
    have hXc : X.card = 2 * k := pairEnds_card_of_injective hinj
    have hfour := Combinatorics.four_disjoint_card_le S R A X hSR hSA hSX hRA hRX hAX
    have hRsmall : R.card < 4 * k := by
      change 4 * k ≤ S.card at hSLarge
      omega
    have hL2 := E.second_optimal hL hbound hinj horder hdegree
    have hA2 : A ⊆ E.second.side i true := E.protected_in_T hbound hinj horder hdegree
    obtain ⟨K, v, hK, hvK, hresult⟩ := hL2.restricted_large_or_linked hcriterion hk hupper hbound hinj horder hdegree hA2 (by omega : A.card ≤ 2) hRsmall
    rcases hresult with hRlarge | hRlinked
    · let Z1 := E.first.treacherousNeighbors i E.firstVertex \ R
      let Z2 := E.second.treacherousNeighbors i E.secondVertex \ R
      let Z3 := K.treacherousNeighbors i v \ R
      have hLK : Related i L K := E.second_related.trans hK.forget
      have hSZ1 : Disjoint S Z1 :=
        (ExtremalOwners.related_treacherous_disjoint_S E.firstRelated hL hbound hinj horder hdegree).symm.mono_right Finset.sdiff_subset
      have hSZ2 : Disjoint S Z2 :=
        (ExtremalOwners.related_treacherous_disjoint_S E.second_related hL hbound hinj horder hdegree).symm.mono_right Finset.sdiff_subset
      have hSZ3 : Disjoint S Z3 :=
        (ExtremalOwners.related_treacherous_disjoint_S hLK hL hbound hinj horder hdegree).symm.mono_right Finset.sdiff_subset
      have disj_sdiff (T : Finset V) : Disjoint R (T \ R) := by
        apply Finset.disjoint_left.mpr
        intro u huR huT
        exact (Finset.mem_sdiff.mp huT).2 huR
      have hRZ1 : Disjoint R Z1 := disj_sdiff _
      have hRZ2 : Disjoint R Z2 := disj_sdiff _
      have hRZ3 : Disjoint R Z3 := disj_sdiff _
      have hZ12 : Disjoint Z1 Z2 := (E.first_second_disjoint hL hsmall hbound hinj horder hdegree).mono Finset.sdiff_subset Finset.sdiff_subset
      have hZ13 : Disjoint Z1 Z3 := (E.first_third_disjoint hL hsmall hbound hinj horder hdegree hK hvK).mono Finset.sdiff_subset Finset.sdiff_subset
      have hZ23 : Disjoint Z2 Z3 := (E.second_third_disjoint hL hsmall hbound hinj horder hdegree hK hvK).mono Finset.sdiff_subset Finset.sdiff_subset
      have hZ1X : Disjoint Z1 X := (E.first.treacherousNeighbors_disjoint_ends i E.firstVertex).mono_left Finset.sdiff_subset
      have hZ2X : Disjoint Z2 X := (E.second.treacherousNeighbors_disjoint_ends i E.secondVertex).mono_left Finset.sdiff_subset
      have hZ3X : Disjoint Z3 X := (K.treacherousNeighbors_disjoint_ends i v).mono_left Finset.sdiff_subset
      have hcount := Combinatorics.six_disjoint_card_le S R Z1 Z2 Z3 X
        hSR hSZ1 hSZ2 hSZ3 hSX hRZ1 hRZ2 hRZ3 hRX hZ12 hZ13 hZ1X hZ23 hZ2X hZ3X
      have h12 : Z2.card ≤ Z1.card := E.first_xi_ge_second hL hsmall hbound hinj horder hdegree
      have h23 : Z3.card ≤ Z2.card := E.second_xi_ge_third hL hsmall hbound hinj horder hdegree hK hvK
      change 4 * k + 3 ≤ R.card + 3 * Z3.card at hRlarge
      omega
    · exact ⟨R, hRlinked⟩
  · exact ⟨S, hSLinked⟩

end HadwigerConstant.Linkage.ThomasWollan.Partial
