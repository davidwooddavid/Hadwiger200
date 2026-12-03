import HadwigerConstant.Districts.ContractionState

/-!
# The literal partition of original names during weighted contraction

Surviving originals, deleted originals of the two types, and the connected
contracted blocks partition the original vertex set. This invariant is
preserved by each actual operation, including singleton contractions.
-/

set_option autoImplicit false
namespace HadwigerConstant.Districts.Weighted
open Graph
open scoped Classical
universe u
variable {V : Type u} [Fintype V] {G : SimpleGraph V}

namespace State
noncomputable def blockVertices (S : State G) : Finset V := S.blocks.biUnion id

omit [Fintype V] in
lemma mem_blockVertices (S : State G) (v : V) :
    v ∈ S.blockVertices ↔ ∃ A ∈ S.blocks, v ∈ A := by
  simp [blockVertices]

omit [Fintype V] in
lemma originals_disjoint_blocks (S : State G) : Disjoint S.originals S.blockVertices := by
  apply Finset.disjoint_left.mpr
  intro v hv hb
  obtain ⟨A, hA, hvA⟩ := (S.mem_blockVertices v).mp hb
  exact Finset.disjoint_left.mp (S.avoids A hA) hvA hv

omit [Fintype V] in
lemma blockVertices_card (S : State G) : S.blockVertices.card = ∑ A ∈ S.blocks, A.card := by
  apply Finset.card_biUnion
  intro A hA B hB hne
  exact S.disjoint A hA B hB hne

end State

structure UsedPartition (S : State G) (Y Z : Finset V) : Prop where
  deleted_disjoint : Disjoint Y Z
  avoids_originals : Disjoint (Y ∪ Z) S.originals
  avoids_blocks : Disjoint (Y ∪ Z) S.blockVertices
  covers : S.originals ∪ (Y ∪ Z) ∪ S.blockVertices = Finset.univ

namespace UsedPartition
variable {S : State G} {Y Z : Finset V}

lemma initial : UsedPartition (State.initial G) ∅ ∅ where
  deleted_disjoint := Finset.disjoint_empty_left _
  avoids_originals := by simp
  avoids_blocks := by simp
  covers := by simp [State.initial]

lemma swap (h : UsedPartition S Y Z) : UsedPartition S Z Y where
  deleted_disjoint := h.deleted_disjoint.symm
  avoids_originals := by simpa only [Finset.union_comm] using h.avoids_originals
  avoids_blocks := by simpa only [Finset.union_comm] using h.avoids_blocks
  covers := by simpa only [Finset.union_comm Z Y] using h.covers

lemma not_mem_deleted (h : UsedPartition S Y Z) (v : S.originals) : v.val ∉ Y ∪ Z := by
  intro hv
  exact Finset.disjoint_left.mp h.avoids_originals hv v.property

lemma delete_left (h : UsedPartition S Y Z) (v : S.originals) :
    UsedPartition (S.deleteOriginal v) (insert v.val Y) Z where
  deleted_disjoint := by
    apply Finset.disjoint_left.mpr
    intro x hx hz
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact h.not_mem_deleted v (Finset.mem_union_right _ hz)
    · exact Finset.disjoint_left.mp h.deleted_disjoint hx hz
  avoids_originals := by
    apply Finset.disjoint_left.mpr
    intro x hx ho
    have ho' : x ∈ S.originals := Finset.mem_of_mem_erase ho
    rcases Finset.mem_union.mp hx with hx | hz
    · rcases Finset.mem_insert.mp hx with hxe | hy
      · exact (Finset.mem_erase.mp ho).1 hxe
      · exact Finset.disjoint_left.mp h.avoids_originals (Finset.mem_union_left _ hy) ho'
    · exact Finset.disjoint_left.mp h.avoids_originals (Finset.mem_union_right _ hz) ho'
  avoids_blocks := by
    apply Finset.disjoint_left.mpr
    intro x hx hb
    change x ∈ S.blockVertices at hb
    rcases Finset.mem_union.mp hx with hx | hz
    · rcases Finset.mem_insert.mp hx with rfl | hy
      · exact Finset.disjoint_left.mp S.originals_disjoint_blocks v.property hb
      · exact Finset.disjoint_left.mp h.avoids_blocks (Finset.mem_union_left _ hy) hb
    · exact Finset.disjoint_left.mp h.avoids_blocks (Finset.mem_union_right _ hz) hb
  covers := by
    ext x
    have hx : x ∈ S.originals ∪ (Y ∪ Z) ∪ S.blockVertices := h.covers.symm ▸ Finset.mem_univ x
    simp only [State.deleteOriginal, State.blockVertices, Finset.mem_union, Finset.mem_erase,
      Finset.mem_insert, Finset.mem_univ, iff_true] at hx ⊢
    by_cases hxe : x = v.val
    · exact Or.inl (Or.inr (Or.inl (Or.inl hxe)))
    · rcases hx with (ho | hy | hz) | hb
      · exact Or.inl (Or.inl ⟨hxe, ho⟩)
      · exact Or.inl (Or.inr (Or.inl (Or.inr hy)))
      · exact Or.inl (Or.inr (Or.inr hz))
      · exact Or.inr hb

lemma delete_right (h : UsedPartition S Y Z) (v : S.originals) :
    UsedPartition (S.deleteOriginal v) Y (insert v.val Z) :=
  (h.swap.delete_left v).swap

lemma contract (h : UsedPartition S Y Z) (A : Finset V) (hAO : A ⊆ S.originals)
    (hconn : (G.induce (A : Set V)).Connected) :
    UsedPartition (S.contractOriginals A hAO hconn) Y Z where
  deleted_disjoint := h.deleted_disjoint
  avoids_originals := h.avoids_originals.mono (Finset.Subset.refl _) Finset.sdiff_subset
  avoids_blocks := by
    apply Finset.disjoint_left.mpr
    intro x hx hb
    obtain ⟨B, hB, hxB⟩ := (State.mem_blockVertices _ x).mp hb
    rcases Finset.mem_insert.mp hB with rfl | hB
    · exact Finset.disjoint_left.mp h.avoids_originals hx (hAO hxB)
    · exact Finset.disjoint_left.mp h.avoids_blocks hx ((S.mem_blockVertices x).mpr ⟨B, hB, hxB⟩)
  covers := by
    ext x
    have hx : x ∈ S.originals ∪ (Y ∪ Z) ∪ S.blockVertices := h.covers.symm ▸ Finset.mem_univ x
    simp only [Finset.mem_univ, iff_true]
    rcases Finset.mem_union.mp hx with hx | hb
    · rcases Finset.mem_union.mp hx with ho | hd
      · by_cases hxA : x ∈ A
        · exact Finset.mem_union_right _ ((State.mem_blockVertices _ x).mpr ⟨A, Finset.mem_insert_self _ _, hxA⟩)
        · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨ho, hxA⟩))
      · exact Finset.mem_union_left _ (Finset.mem_union_right _ hd)
    · obtain ⟨B, hB, hxB⟩ := (S.mem_blockVertices x).mp hb
      exact Finset.mem_union_right _ ((State.mem_blockVertices _ x).mpr ⟨B, Finset.mem_insert_of_mem hB, hxB⟩)

lemma card_identity (h : UsedPartition S Y Z) :
    Fintype.card V = S.originals.card + Y.card + Z.card + ∑ A ∈ S.blocks, A.card := by
  have hd : Disjoint (S.originals ∪ (Y ∪ Z)) S.blockVertices :=
    Finset.disjoint_union_left.mpr ⟨S.originals_disjoint_blocks, h.avoids_blocks⟩
  have hdO : Disjoint S.originals (Y ∪ Z) := h.avoids_originals.symm
  have hc := Finset.card_union_of_disjoint hd
  rw [h.covers, Finset.card_univ, Finset.card_union_of_disjoint hdO,
    Finset.card_union_of_disjoint h.deleted_disjoint, S.blockVertices_card] at hc
  omega

end UsedPartition
end HadwigerConstant.Districts.Weighted
