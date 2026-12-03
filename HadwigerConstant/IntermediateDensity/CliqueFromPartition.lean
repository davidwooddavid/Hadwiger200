import HadwigerConstant.IntermediateDensity.FamilySelection
import HadwigerConstant.IntermediateDensity.ConnectedBranchModel
import HadwigerConstant.IntermediateDensity.SuitableBlockDegree
import HadwigerConstant.Graph.InducedFlatten

/-!
# The actual clique model from the partition and sampled suitable blocks

The finite first moment selects the actual blocks in H[S]. Their vertex
sets are then mapped to the original vertices. The component construction
uses the reserve R to connect every selected block without losing any
edge between blocks.
-/

namespace HadwigerConstant.IntermediateDensity
open Graph Probability
open Arithmetic.IntermediateDensity
open scoped Classical
noncomputable section
universe u
variable {V : Type u} [Fintype V]
set_option maxHeartbeats 1500000

theorem clique_minor_from_partition_of_failure_bounds (H : SimpleGraph V) (t : ℕ)
    (r : Arithmetic.IntermediateDensityRow) (ht : Real.exp 11 ≤ (t : ℝ))
    (hlog : Real.log (t : ℝ) ≤ 1000) (S R : Finset V) (hSR : Disjoint S R)
    (hcard : blockCount t*rowB r ≤ Fintype.card (S : Set V))
    (hN : (108/5 : ℝ)*Real.exp 11 ≤ Fintype.card (S : Set V))
    (hbad : ∀ i : Fin (blockCount t), eventProbability
      (orderedBlockLaw (V := (S : Set V)) (blockCount t) (rowB r) hcard)
      {e | ¬SuitableBlock (H.induce (S : Set V)) (rowAlpha r : ℝ) (blockEmbedding e i)} ≤
        (213/25000 : ℝ))
    (hCommon : ∀ v ∈ S, ∀ w ∈ S, v ≠ w → 5*t < (R ∩ commonNeighbours H v w).card) :
    HasCliqueMinor H t := by
  obtain ⟨f,hGood,hDis,hEdges⟩ := exists_suitable_disjoint_embeddings_of_failure_bounds
    (H.induce (S : Set V)) t r ht hlog hcard hN hbad
  let B (i : Fin t) := flatSet S (embeddingSet (f i))
  have hb : 1 ≤ rowB r := by have hh := (row_bounds r).2.2.1; omega
  apply clique_minor_of_small_sets_with_reserve S R hSR B
  · intro i
    exact flatSet_subset S _
  · intro i j hij
    apply Finset.disjoint_left.mpr
    intro v hv hw
    obtain ⟨x,hx,hxv⟩ := Finset.mem_image.mp hv
    obtain ⟨y,hy,hyv⟩ := Finset.mem_image.mp hw
    have hxy : x = y := Subtype.ext (hxv.trans hyv.symm)
    exact Finset.disjoint_left.mp (hDis hij) hx (hxy.symm ▸ hy)
  · intro i
    rw [show B i = flatSet S (embeddingSet (f i)) from rfl, flatSet_card, embeddingSet_card,
      Fintype.card_fin]
    exact (row_bounds r).2.2.2.1
  · intro i
    have hmin := (hGood i).minDegree hb
    have he : ((H.induce (S : Set V)).induce (embeddingSet (f i) : Set (S : Set V))).minDegree =
        (H.induce (B i : Set V)).minDegree := by
      convert (flattenIso H S (embeddingSet (f i))).minDegree_eq using 1
    exact he ▸ hmin
  · intro i j hij
    obtain ⟨x,hx,y,hy,hxy⟩ := hEdges i j hij
    exact ⟨x.val,Finset.mem_image.mpr ⟨x,hx,rfl⟩,
      y.val,Finset.mem_image.mpr ⟨y,hy,rfl⟩,hxy⟩
  · exact hCommon

end
end HadwigerConstant.IntermediateDensity
