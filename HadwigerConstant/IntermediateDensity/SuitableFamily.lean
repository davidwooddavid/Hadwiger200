import HadwigerConstant.IntermediateDensity.CliqueFromPartition
import HadwigerConstant.IntermediateDensity.FamilySelection
import HadwigerConstant.IntermediateDensity.BlockEvents
import HadwigerConstant.IntermediateDensity.UnsuitableProbability

/-!
# Suitable pairwise adjacent blocks from the actual degree threshold

The native bad-block bound and actual ordered-family marginal law
discharge the last probability premise of the finite first moment.
Every conclusion below is an actual graph/set property.
-/

namespace HadwigerConstant.IntermediateDensity
open Graph Probability
open Arithmetic.IntermediateDensity
open scoped Classical
noncomputable section
universe u
variable {V : Type u} [Fintype V]
set_option maxHeartbeats 1500000

lemma ordered_unsuitable_bound (G : SimpleGraph V) (t : ℕ)
    (r : Arithmetic.IntermediateDensityRow)
    (hcard : blockCount t*rowB r ≤ Fintype.card V)
    (hdegree : MinDegreeProportion G (rowP r)) (i : Fin (blockCount t)) :
    eventProbability (orderedBlockLaw (blockCount t) (rowB r) hcard)
      {e | ¬SuitableBlock G (rowAlpha r : ℝ) (blockEmbedding e i)} ≤ (213/25000 : ℝ) := by
  have hb : rowB r ≤ Fintype.card V := by
    have hh := (Fintype.card_le_of_embedding (blockPosition (b := rowB r) i)).trans
      (show Fintype.card (Fin (blockCount t) × Fin (rowB r)) ≤ Fintype.card V by
        simpa only [Fintype.card_prod, Fintype.card_fin] using hcard)
    simpa only [Fintype.card_fin] using hh
  have hnative := unsuitable_probability_le G (rowP r) (rowAlpha r : ℝ)
    (row_bounds r).1.le (row_bounds r).2.1.le hdegree (row_bounds r).2.2.1 hb
  calc
    _ = eventProbability (uniformEmbedding (I := Fin (rowB r))
        (by simpa only [Fintype.card_fin] using hb))
          {f | ¬SuitableBlock G (rowAlpha r : ℝ) f} :=
      orderedBlockLaw_event_block hcard i _
    _ ≤ _ := hnative
    _ ≤ (213/25000 : ℝ) := (row_unsuitable_source_bound r).le

theorem exists_suitable_disjoint_embeddings (G : SimpleGraph V) (t : ℕ)
    (r : Arithmetic.IntermediateDensityRow) (ht : Real.exp 11 ≤ (t : ℝ))
    (hlog : Real.log (t : ℝ) ≤ 1000)
    (hcard : blockCount t*rowB r ≤ Fintype.card V)
    (hN : (108/5 : ℝ)*Real.exp 11 ≤ Fintype.card V)
    (hdegree : MinDegreeProportion G (rowP r)) :
    ∃ f : Fin t → (Fin (rowB r) ↪ V),
      (∀ i, SuitableBlock G (rowAlpha r : ℝ) (f i)) ∧
      Pairwise (fun i j => Disjoint (embeddingSet (f i)) (embeddingSet (f j))) ∧
      ∀ i j, i ≠ j → ∃ x ∈ embeddingSet (f i), ∃ y ∈ embeddingSet (f j), G.Adj x y :=
  exists_suitable_disjoint_embeddings_of_failure_bounds G t r ht hlog hcard hN
    (ordered_unsuitable_bound G t r hcard hdegree)

/-- The complete actual graph construction once the uniform partition has
its two stated graph properties. All sampling probabilities are discharged. -/
theorem clique_minor_from_partition (H : SimpleGraph V) (t : ℕ)
    (r : Arithmetic.IntermediateDensityRow) (ht : Real.exp 11 ≤ (t : ℝ))
    (hlog : Real.log (t : ℝ) ≤ 1000) (S R : Finset V) (hSR : Disjoint S R)
    (hcard : blockCount t*rowB r ≤ Fintype.card (S : Set V))
    (hN : (108/5 : ℝ)*Real.exp 11 ≤ Fintype.card (S : Set V))
    (hdegree : MinDegreeProportion (H.induce (S : Set V)) (rowP r))
    (hCommon : ∀ v ∈ S, ∀ w ∈ S, v ≠ w → 5*t < (R ∩ commonNeighbours H v w).card) :
    HasCliqueMinor H t :=
  clique_minor_from_partition_of_failure_bounds H t r ht hlog S R hSR hcard hN
    (ordered_unsuitable_bound (H.induce (S : Set V)) t r hcard hdegree) hCommon

end
end HadwigerConstant.IntermediateDensity
