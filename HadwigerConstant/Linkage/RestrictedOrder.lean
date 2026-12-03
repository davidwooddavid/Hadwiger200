import HadwigerConstant.Linkage.TreacherousPositions
import HadwigerConstant.Linkage.Optimal

/-! # The actual restricted-closure order bound in TW Claim4.14 -/

set_option autoImplicit false
namespace HadwigerConstant.Linkage.ThomasWollan.Partial
open Graph Paths
open scoped Classical
universe u
variable {V : Type u} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {k bound : ℕ}
variable {ends : Fin k → Bool → V} {L : Partial G ends bound} {i : Fin k}

lemma treacherousVertices_subset_vertices (L : Partial G ends bound) (i : Fin k) :
    L.treacherousVertices i ⊆ L.vertices := by
  intro u hu
  obtain ⟨v, htr⟩ := mem_treacherousVertices.mp hu
  exact htr.internal

lemma treacherousVertices_card_sum (L : Partial G ends bound) (i : Fin k) :
    (L.treacherousVertices i).card = ∑ j, (L.treacherousVertices i ∩ L.branch j).card := by
  have heq : L.treacherousVertices i =
      Finset.univ.biUnion (fun j => L.treacherousVertices i ∩ L.branch j) := by
    ext u
    constructor
    · intro hu
      obtain ⟨j, hj, huB⟩ := Finset.mem_biUnion.mp (L.treacherousVertices_subset_vertices i hu)
      exact Finset.mem_biUnion.mpr ⟨j, hj, Finset.mem_inter.mpr ⟨hu, huB⟩⟩
    · intro hu
      obtain ⟨j, hj, huB⟩ := Finset.mem_biUnion.mp hu
      exact (Finset.mem_inter.mp huB).1
  conv_lhs => rw [heq]
  apply Finset.card_biUnion
  intro j _ l _ hjl
  exact (L.disjoint hjl).mono Finset.inter_subset_right Finset.inter_subset_right

lemma IsMinimum.treacherousVertices_card_le (hL : L.IsMinimum) (hupper : bound ≤ 5) :
    (L.treacherousVertices i).card ≤ 2 * k := by
  rw [treacherousVertices_card_sum]
  calc
    ∑ j, (L.treacherousVertices i ∩ L.branch j).card ≤ ∑ _j : Fin k, 2 :=
      Finset.sum_le_sum (fun j _ => hL.treacherous_on_branch_le_two hupper j)
    _ = 2 * k := by simp [mul_comm]

/-- These are the actual T-side vertices adjacent to at least one
actual treacherous vertex. Each treacherous vertex has only one owner. -/
noncomputable def treacherousOwners (L : Partial G ends bound) (i : Fin k) : Finset V :=
  (L.treacherousVertices i).biUnion (fun u => G.neighborFinset u ∩ L.side i true)

lemma mem_treacherousOwners {v : V} : v ∈ L.treacherousOwners i ↔
    ∃ u, u ∈ L.treacherousVertices i ∧ G.Adj u v ∧ v ∈ L.side i true := by
  simp only [treacherousOwners, Finset.mem_biUnion, Finset.mem_inter, SimpleGraph.mem_neighborFinset]

lemma IsMinimum.treacherousOwners_card_le (hL : L.IsMinimum) (hupper : bound ≤ 5) :
    (L.treacherousOwners i).card ≤ 2 * k := by
  have hsum : (∑ u ∈ L.treacherousVertices i, (G.neighborFinset u ∩ L.side i true).card) ≤
      (L.treacherousVertices i).card := by
    calc
      (∑ u ∈ L.treacherousVertices i, (G.neighborFinset u ∩ L.side i true).card) ≤
          ∑ _u ∈ L.treacherousVertices i, 1 := by
        apply Finset.sum_le_sum
        intro u hu
        obtain ⟨v, htr⟩ := mem_treacherousVertices.mp hu
        have hsub : G.neighborFinset u ∩ L.side i true ⊆ {v} := by
          intro w hw
          obtain ⟨hwN, hwT⟩ := Finset.mem_inter.mp hw
          exact Finset.mem_singleton.mpr (htr.unique hwT ((G.mem_neighborFinset _ _).mp hwN))
        exact (Finset.card_le_card hsub).trans_eq (Finset.card_singleton v)
      _ = (L.treacherousVertices i).card := by simp
  exact (Finset.card_biUnion_le).trans (hsum.trans (hL.treacherousVertices_card_le hupper))

/-- Full source Claim4.14, for any protected T-side set of order at most
two. The chosen exterior vertex has no treacherous neighbour. -/
theorem IsOptimal.restricted_card_lower (hL : L.IsOptimal i) (hupper : bound ≤ 5)
    (hbound : 5 ≤ bound) (hinj : Function.Injective (Function.uncurry ends))
    (horder : Fintype.card V ≤ 10 * k) (hdegree : ∀ v, 5 * k ≤ G.degree v)
    {A : Finset V} (hA : A ⊆ L.side i true) (hAc : A.card ≤ 2) :
    3 * k ≤ (L.restrictedClosure i A).card := by
  have hT : 2 * k + 3 ≤ (L.side i true).card :=
    hL.minimum.side_card_lower hbound hinj horder hdegree i hL.unresolved true
      (Finset.card_pos.mp (hL.side_positive true))
  have howners := hL.minimum.treacherousOwners_card_le (i := i) hupper
  have hremove : (A ∪ L.treacherousOwners i).card < (L.side i true).card :=
    lt_of_le_of_lt (Finset.card_union_le _ _) (by omega)
  obtain ⟨v, hvT, hvNot⟩ := Finset.exists_mem_notMem_of_card_lt_card hremove
  have hvA : v ∉ A := fun h => hvNot (Finset.mem_union_left _ h)
  have hvOwners : v ∉ L.treacherousOwners i := fun h => hvNot (Finset.mem_union_right _ h)
  have hvR : v ∈ L.restrictedClosure i A := L.side_sdiff_subset_restrictedClosure i A
    (Finset.mem_sdiff.mpr ⟨hvT, hvA⟩)
  have hv : v ∉ L.vertices := L.side_outside i true hvT
  have hTrEmpty : L.treacherousNeighbors i v = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro u hu
    have htr := mem_treacherousNeighbors.mp hu
    apply hvOwners
    exact mem_treacherousOwners.mpr ⟨u, mem_treacherousVertices.mpr ⟨v, htr⟩, htr.adjacent.symm, hvT⟩
  have hd := hL.minimum.restricted_degree_count hL.unresolved hbound hinj horder hdegree hA v hvR hv
  rw [hTrEmpty, Finset.empty_sdiff, Finset.card_empty, add_zero] at hd
  have hsub : G.neighborFinset v ∩ L.restrictedClosure i A ⊆ (L.restrictedClosure i A).erase v := by
    intro w hw
    obtain ⟨hwN, hwR⟩ := Finset.mem_inter.mp hw
    exact Finset.mem_erase.mpr ⟨((G.mem_neighborFinset _ _).mp hwN).ne.symm, hwR⟩
  have hc := Finset.card_le_card hsub
  have he := Finset.card_erase_add_one hvR
  omega

end HadwigerConstant.Linkage.ThomasWollan.Partial
