import HadwigerConstant.Probability.UniformEmbeddingHit
import Mathlib.Combinatorics.SimpleGraph.DegreeSum

/-!
# The literal suitable-block predicate in Lemma `finite:90`

Uncovered vertices range over the entire ambient graph. Every vertex in
the selected block must have at least five neighbours within that block.
-/
namespace HadwigerConstant.IntermediateDensity
open scoped Classical
noncomputable section
universe u
variable {V : Type u} [Fintype V]
open Probability

/-- Vertices with no neighbour in the specified block. -/
def uncovered (G : SimpleGraph V) (B : Finset V) : Finset V :=
  Finset.univ.filter (fun v => ∀ w ∈ B, ¬G.Adj v w)

lemma mem_uncovered (G : SimpleGraph V) (B : Finset V) (v : V) :
    v ∈ uncovered G B ↔ ∀ w ∈ B, ¬G.Adj v w := by
  simp [uncovered]

lemma mem_uncovered_embedding (G : SimpleGraph V) {b : ℕ} (f : Fin b ↪ V) (v : V) :
    v ∈ uncovered G (embeddingSet f) ↔ ∀ i, ¬G.Adj v (f i) := by
  simp only [mem_uncovered, mem_embeddingSet]
  constructor
  · intro h i
    exact h (f i) ⟨i,rfl⟩
  · rintro h w ⟨i,rfl⟩
    exact h i

/-- Both conditions in the paper's definition of a suitable sampled block. -/
def SuitableBlock (G : SimpleGraph V) (α : ℝ) {b : ℕ} (f : Fin b ↪ V) : Prop :=
  (∀ i, 5 ≤ ((embeddingSet f).filter (G.Adj (f i))).card) ∧
    ((uncovered G (embeddingSet f)).card : ℝ) ≤ (Fintype.card V : ℝ)*Real.exp (-α)

lemma SuitableBlock.uncovered_bound (G : SimpleGraph V) (α : ℝ) {b : ℕ}
    (f : Fin b ↪ V) (h : SuitableBlock G α f) :
    ((uncovered G (embeddingSet f)).card : ℝ) ≤ (Fintype.card V : ℝ)*Real.exp (-α) := h.2

end
end HadwigerConstant.IntermediateDensity
