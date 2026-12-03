import HadwigerConstant.Graph.SetContractionDegrees
import HadwigerConstant.Districts.ContractionProcess
import HadwigerConstant.Districts.UsedPartition

/-!
# Original-name incidences with the contracted blocks

These are actual original edges, including edges to vertices deleted
later. A crowded deletion is therefore charged to a monotone quantity
that can subsequently be counted in the restored bipartite minor.
-/

set_option autoImplicit false
namespace HadwigerConstant.Districts.Weighted
open Graph
open scoped Classical
universe u
variable {V : Type u} {G : SimpleGraph V}

noncomputable def blockNeighbors (C : Finset (Finset V)) (v : V) : Finset (Finset V) :=
  C.filter (fun A => ∃ w ∈ A, G.Adj v w)

noncomputable def blockIncidence (C : Finset (Finset V)) (Y : Finset V) : ℕ :=
  ∑ y ∈ Y, (blockNeighbors (G := G) C y).card

lemma blockNeighbors_mono {C D : Finset (Finset V)} (hCD : C ⊆ D) (v : V) :
    blockNeighbors (G := G) C v ⊆ blockNeighbors (G := G) D v := by
  intro A hA
  exact Finset.mem_filter.mpr ⟨hCD (Finset.mem_filter.mp hA).1, (Finset.mem_filter.mp hA).2⟩

lemma blockIncidence_mono {C D : Finset (Finset V)} (hCD : C ⊆ D) (Y : Finset V) :
    blockIncidence (G := G) C Y ≤ blockIncidence (G := G) D Y := by
  apply Finset.sum_le_sum
  intro y _
  exact Finset.card_le_card (blockNeighbors_mono hCD y)

lemma blockIncidence_insert (C : Finset (Finset V)) (Y : Finset V) (v : V) (hv : v ∉ Y) :
    blockIncidence (G := G) C (insert v Y) = blockIncidence (G := G) C Y +
      (blockNeighbors (G := G) C v).card := by
  unfold blockIncidence
  rw [Finset.sum_insert hv]
  exact add_comm _ _

namespace State
variable (S : State G)

lemma original_block_adj (v : S.originals) (A : S.blocks) :
    S.graph.Adj (Sum.inr v) (Sum.inl A) ↔ ∃ w ∈ A.val, G.Adj v.val w := by
  constructor
  · rintro ⟨_, z, hz, w, hw, hzw⟩
    have hzv := Finset.mem_singleton.mp hz
    exact ⟨w, hw, hzv ▸ hzw⟩
  · rintro ⟨w, hw, hvw⟩
    exact ⟨Sum.inr_ne_inl, v.val, Finset.mem_singleton_self _, w, hw, hvw⟩

lemma contractedNeighbors_original_count (v : S.originals) :
    (contractedNeighbors S v).card = (blockNeighbors (G := G) S.blocks v.val).card := by
  have heq : (contractedNeighbors S v).image Subtype.val = blockNeighbors (G := G) S.blocks v.val := by
    ext A
    simp only [Finset.mem_image, contractedNeighbors, Finset.mem_filter, Finset.mem_univ,
      true_and, blockNeighbors]
    constructor
    · rintro ⟨B, hB, rfl⟩
      exact ⟨B.property, (S.original_block_adj v B).mp hB⟩
    · rintro ⟨hA, hw⟩
      exact ⟨⟨A, hA⟩, (S.original_block_adj v ⟨A, hA⟩).mpr hw, rfl⟩
  have hc := Finset.card_image_of_injective (contractedNeighbors S v) Subtype.val_injective
  rw [heq] at hc
  exact hc.symm

variable [Fintype V]
lemma block_weight_total : (∑ A ∈ S.blocks, degreeWeight G A) ≤ 2 * (edgeCount G : ℝ) := by
  have heq : (∑ A ∈ S.blocks, degreeWeight G A) = degreeWeight G S.blockVertices := by
    unfold degreeWeight State.blockVertices
    exact (Finset.sum_biUnion (fun A hA B hB hne => S.disjoint A hA B hB hne)).symm
  rw [heq]
  exact degreeWeight_le_total _

end State
end HadwigerConstant.Districts.Weighted
