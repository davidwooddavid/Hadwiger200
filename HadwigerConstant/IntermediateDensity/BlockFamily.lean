import HadwigerConstant.Probability.UniformTwoBlocks
import HadwigerConstant.Probability.UniformSubset

/-!
# The actual ordered family of disjoint branch blocks

One uniform injection assigns distinct vertices to all q*b positions.
Each labelled b-block has the full uniform without-replacement law.
The blocks are disjoint for every outcome, including zero-mass outcomes.
-/

namespace HadwigerConstant.IntermediateDensity
open Probability
open scoped Classical
noncomputable section
universe u
variable {V : Type u} [Fintype V]

def blockPosition {q b : ℕ} (i : Fin q) : Fin b ↪ Fin q × Fin b :=
  ⟨fun j => (i,j), by intro j k h; exact congrArg Prod.snd h⟩

def blockEmbedding {q b : ℕ} (e : Fin q × Fin b ↪ V) (i : Fin q) : Fin b ↪ V :=
  (blockPosition i).trans e

def blockSet {q b : ℕ} (e : Fin q × Fin b ↪ V) (i : Fin q) : Finset V :=
  embeddingSet (blockEmbedding e i)

omit [Fintype V] in
lemma blockSet_card {q b : ℕ} (e : Fin q × Fin b ↪ V) (i : Fin q) : (blockSet e i).card = b := by
  rw [blockSet, embeddingSet_card, Fintype.card_fin]

omit [Fintype V] in
lemma blockSet_disjoint {q b : ℕ} (e : Fin q × Fin b ↪ V) :
    Pairwise fun i j => Disjoint (blockSet e i) (blockSet e j) := by
  intro i j hij
  apply Finset.disjoint_left.mpr
  intro v hv hw
  obtain ⟨a,ha⟩ := (mem_embeddingSet _ _).mp hv
  obtain ⟨b,hb⟩ := (mem_embeddingSet _ _).mp hw
  exact hij (congrArg Prod.fst (e.injective (ha.trans hb.symm)))

omit [Fintype V] in
lemma blockPosition_disjoint {q b : ℕ} {i j : Fin q} (hij : i ≠ j) :
    Disjoint (Set.range (blockPosition (b := b) i)) (Set.range (blockPosition (b := b) j)) := by
  apply Set.disjoint_left.mpr
  rintro x ⟨a,ha⟩ ⟨b,hb⟩
  exact hij (congrArg Prod.fst (ha.trans hb.symm))

def orderedBlockLaw (q b : ℕ) (h : q*b ≤ Fintype.card V) : PMF (Fin q × Fin b ↪ V) :=
  uniformEmbedding (by simpa only [Fintype.card_prod, Fintype.card_fin] using h)

lemma orderedBlockLaw_map_block {q b : ℕ} (h : q*b ≤ Fintype.card V) (i : Fin q) :
    (orderedBlockLaw q b h).map (fun e => blockEmbedding e i) =
      uniformEmbedding (I := Fin b) (by
        have hh := (Fintype.card_le_of_embedding (blockPosition (b := b) i)).trans
          (show Fintype.card (Fin q × Fin b) ≤ Fintype.card V by
            simpa only [Fintype.card_prod, Fintype.card_fin] using h)
        exact hh) := by
  exact uniformEmbedding_map_restrict (blockPosition i) _

end
end HadwigerConstant.IntermediateDensity
