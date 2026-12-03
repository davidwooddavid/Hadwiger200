import HadwigerConstant.Districts.ContractionState
import HadwigerConstant.Graph.SetContraction

/-!
# Actual original vertex subsets and their degree weights

The contraction operation takes a finite subset of surviving original
names. This file identifies that set with its actual vertices in the
current graph and bounds its current degree weight by the old original
degree sum, using the checked singleton-branch degree injection.
-/

set_option autoImplicit false
namespace HadwigerConstant.Districts.Weighted.State

open Graph
open scoped Classical
universe u
variable {V : Type u} [Fintype V] {G : SimpleGraph V}
variable (S : State G)

noncomputable def originalSet (A : Finset V) : Finset S.Vertex :=
  Finset.univ.filter (fun x => match x with
    | Sum.inl _ => False
    | Sum.inr v => v.val ∈ A)

omit [Fintype V] in
@[simp] lemma inl_not_mem_originalSet (A : Finset V) (B : S.blocks) : Sum.inl B ∉ S.originalSet A := by
  simp [originalSet]

omit [Fintype V] in
@[simp] lemma inr_mem_originalSet (A : Finset V) (v : S.originals) :
    Sum.inr v ∈ S.originalSet A ↔ v.val ∈ A := by simp [originalSet]

noncomputable def originalSetEquiv (A : Finset V) (hAO : A ⊆ S.originals) : (S.originalSet A) ≃ A where
  toFun x := by
    rcases x with ⟨x, hx⟩
    cases x with
    | inl B => exact (S.inl_not_mem_originalSet A B hx).elim
    | inr v => exact ⟨v.val, (S.inr_mem_originalSet A v).mp hx⟩
  invFun a := ⟨Sum.inr ⟨a.val, hAO a.property⟩, (S.inr_mem_originalSet A _).mpr a.property⟩
  left_inv x := by
    rcases x with ⟨x, hx⟩
    cases x with
    | inl B => exact (S.inl_not_mem_originalSet A B hx).elim
    | inr v => rfl
  right_inv a := rfl

omit [Fintype V] in
lemma originalSet_card (A : Finset V) (hAO : A ⊆ S.originals) : (S.originalSet A).card = A.card := by
  have h := Fintype.card_congr (S.originalSetEquiv A hAO)
  simpa only [Fintype.card_coe] using h

omit [Fintype V] in
lemma originalSet_weight (A : Finset V) (hAO : A ⊆ S.originals) :
    degreeWeight S.graph (S.originalSet A) =
      ∑ a : A, (S.graph.degree (Sum.inr ⟨a.val, hAO a.property⟩) : ℝ) := by
  rw [degreeWeight, ← Finset.sum_coe_sort]
  apply Fintype.sum_equiv (S.originalSetEquiv A hAO)
  intro x
  rcases x with ⟨x, hx⟩
  cases x with
  | inl B => exact (S.inl_not_mem_originalSet A B hx).elim
  | inr v => rfl

lemma originalSet_weight_le (A : Finset V) (hAO : A ⊆ S.originals) :
    degreeWeight S.graph (S.originalSet A) ≤ degreeWeight G A := by
  rw [S.originalSet_weight A hAO]
  have hright : degreeWeight G A = ∑ a : A, (G.degree a.val : ℝ) := by
    unfold degreeWeight
    exact (Finset.sum_coe_sort A (fun v : V => (G.degree v : ℝ))).symm
  rw [hright]
  apply Finset.sum_le_sum
  intro a _
  exact_mod_cast S.original_degree_le ⟨a.val, hAO a.property⟩

end HadwigerConstant.Districts.Weighted.State
