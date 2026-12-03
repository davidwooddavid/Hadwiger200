import HadwigerConstant.IntermediateDensity.BlockFamily
import HadwigerConstant.IntermediateDensity.NonadjacentBlocks
import HadwigerConstant.IntermediateDensity.UnsuitableDefinitions

/-! # The actual nonadjacent suitable-pair bound for the ordered family -/

namespace HadwigerConstant.IntermediateDensity
open Probability
open scoped Classical
noncomputable section
universe u
variable {V : Type u} [Fintype V]

lemma blockUncovered_eq_uncovered (G : SimpleGraph V) {b : ℕ} (f : Fin b ↪ V) :
    blockUncovered G f = uncovered G (embeddingSet f) := by
  ext v
  simp only [blockUncovered, Finset.mem_filter, Finset.mem_univ, true_and,
    mem_uncovered_embedding]

def BlocksAdjacent (G : SimpleGraph V) {q b : ℕ} (e : Fin q × Fin b ↪ V)
    (i j : Fin q) : Prop := ∃ a c, G.Adj (e (i,a)) (e (j,c))

omit [Fintype V] in
lemma blocksAdjacent_symmetric (G : SimpleGraph V) {q b : ℕ} (e : Fin q × Fin b ↪ V) :
    Std.Symm (BlocksAdjacent G e) := ⟨by
  intro i j h
  obtain ⟨a,c,hac⟩ := h
  exact ⟨c,a,hac.symm⟩⟩

theorem orderedBlockLaw_suitable_nonadjacent (G : SimpleGraph V) (q b : ℕ)
    (hcard : q*b ≤ Fintype.card V) (alpha : ℝ)
    (hN : (108/5 : ℝ)*Real.exp 11 ≤ Fintype.card V) (hb : b ≤ 35)
    (i j : Fin q) (hij : i ≠ j) :
    eventProbability (orderedBlockLaw q b hcard) {e |
      SuitableBlock G alpha (blockEmbedding e i) ∧
        SuitableBlock G alpha (blockEmbedding e j) ∧ ¬BlocksAdjacent G e i j} ≤
      2*Real.exp (-alpha*(b : ℝ)) := by
  have hh := two_good_blocks_nonadjacent_probability_le G b
    (blockPosition i) (blockPosition j) (blockPosition_disjoint hij)
    (show Fintype.card (Fin q × Fin b) ≤ Fintype.card V by
      simpa only [Fintype.card_prod, Fintype.card_fin] using hcard)
    (SuitableBlock G alpha) alpha hN hb (fun f hf => by
      rw [blockUncovered_eq_uncovered]
      exact hf.2)
  convert hh using 1
  congr 1
  ext e
  simp [BlocksAdjacent, EmbeddingsNonadjacent, blockEmbedding, blockPosition]

end
end HadwigerConstant.IntermediateDensity
