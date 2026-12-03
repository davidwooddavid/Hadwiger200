import HadwigerConstant.Districts.OriginalSetIso
import HadwigerConstant.Districts.ContractionProcess

/-!
# The contracted marker set and original-name recovery

Every current vertex is either an old contracted block or an unchanged
original. A finite set avoiding all contracted markers therefore has
exactly the original-name inducing set recovered here. These identities
keep the final extracted graph in the original ambient graph.
-/

set_option autoImplicit false
namespace HadwigerConstant.Districts.Weighted.State

open Graph
open scoped Classical
universe u
variable {V : Type u} {G : SimpleGraph V}
variable (S : State G)

noncomputable def contractedSet : Finset S.Vertex := Finset.univ.image Sum.inl

@[simp] lemma inl_mem_contractedSet (A : S.blocks) : Sum.inl A ∈ S.contractedSet := by
  exact Finset.mem_image.mpr ⟨A, Finset.mem_univ _, rfl⟩

@[simp] lemma inr_not_mem_contractedSet (v : S.originals) : Sum.inr v ∉ S.contractedSet := by
  simp [contractedSet]

lemma contractedSet_card : S.contractedSet.card = S.blocks.card := by
  rw [contractedSet, Finset.card_image_of_injective _ Sum.inl_injective, Finset.card_univ, Fintype.card_coe]

lemma contracted_neighbor_card (v : S.originals) :
    (S.graph.neighborFinset (Sum.inr v) ∩ S.contractedSet).card = (contractedNeighbors S v).card := by
  have heq : S.graph.neighborFinset (Sum.inr v) ∩ S.contractedSet =
      (contractedNeighbors S v).image Sum.inl := by
    ext x
    cases x with
    | inl A => simp [contractedSet, contractedNeighbors]
    | inr w => simp [contractedSet]
  rw [heq, Finset.card_image_of_injective _ Sum.inl_injective]

noncomputable def originalNames (R : Finset S.Vertex) : Finset V := R.toRight.image Subtype.val

lemma originalNames_subset (R : Finset S.Vertex) : S.originalNames R ⊆ S.originals := by
  intro v hv
  obtain ⟨w, _, rfl⟩ := Finset.mem_image.mp hv
  exact w.property

lemma originalSet_originalNames (R : Finset S.Vertex) (hR : Disjoint R S.contractedSet) :
    S.originalSet (S.originalNames R) = R := by
  ext x
  cases x with
  | inl A =>
    have hnot : Sum.inl A ∉ R := fun h => Finset.disjoint_left.mp hR h (S.inl_mem_contractedSet A)
    simp only [S.inl_not_mem_originalSet, hnot]
  | inr v =>
    rw [S.inr_mem_originalSet]
    constructor
    · intro hv
      obtain ⟨w, hw, heq⟩ := Finset.mem_image.mp hv
      have hwv : w = v := Subtype.ext heq
      subst w
      exact Finset.mem_toRight.mp hw
    · intro hv
      exact Finset.mem_image.mpr ⟨v, Finset.mem_toRight.mpr hv, rfl⟩

lemma originalSet_insert (A : Finset V) (z : S.originals) :
    S.originalSet (insert z.val A) = insert (Sum.inr z) (S.originalSet A) := by
  ext x
  cases x with
  | inl B => simp [originalSet]
  | inr v =>
    rw [S.inr_mem_originalSet]
    simp only [Finset.mem_insert, Sum.inr.injEq, S.inr_mem_originalSet]
    exact or_congr Subtype.ext_iff.symm Iff.rfl

end HadwigerConstant.Districts.Weighted.State
