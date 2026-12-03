import HadwigerConstant.IntermediateDensity.UnsuitableDegree

/-! # The full exact unsuitable-block bound in Lemma 12.2 -/
namespace HadwigerConstant.IntermediateDensity
open scoped Classical
noncomputable section
universe u
variable {V : Type u} [Fintype V]
open Probability

lemma probability_union_le {Ω : Type*} [Fintype Ω] (P : PMF Ω) (A B : Set Ω) :
    eventProbability P (A ∪ B) ≤ eventProbability P A+eventProbability P B := by
  rw [eventProbability,eventProbability,eventProbability,← expect_indicator,
    ← expect_indicator,← expect_indicator,← expect_add]
  apply expect_mono
  intro ω
  by_cases hA : ω ∈ A <;> by_cases hB : ω ∈ B <;> simp [hA,hB]

/-- The literal source bound, with the same two summands and the exact
without-replacement sampling law. -/
theorem unsuitable_probability_le (G : SimpleGraph V) (p α : ℝ)
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hdeg : MinDegreeProportion G p)
    {b : ℕ} (hb5 : 5 ≤ b) (hb : b ≤ Fintype.card V) :
    eventProbability (uniformEmbedding (by simpa only [Fintype.card_fin] using hb))
      {f : Fin b ↪ V | ¬SuitableBlock G α f} ≤
      Real.exp α*(1-p)^b+(b : ℝ)*((b-1).choose 4 : ℝ)*(1-p)^(b-5) := by
  let A : Set (Fin b ↪ V) := {f | (Fintype.card V : ℝ)*Real.exp (-α) <
    ((uncovered G (embeddingSet f)).card : ℝ)}
  let B : Set (Fin b ↪ V) :=
    {f | ¬∀ i, 5 ≤ ((embeddingSet f).filter (G.Adj (f i))).card}
  have he : {f : Fin b ↪ V | ¬SuitableBlock G α f} = A ∪ B := by
    ext f
    simp only [SuitableBlock,A,B,Set.mem_setOf_eq,Set.mem_union,not_and_or,not_le]
    exact or_comm
  rw [he]
  calc
    _ ≤ eventProbability (uniformEmbedding (by simpa only [Fintype.card_fin] using hb)) A+
        eventProbability (uniformEmbedding (by simpa only [Fintype.card_fin] using hb)) B :=
      probability_union_le _ _ _
    _ ≤ _ := add_le_add
      (uncovered_failure_probability_le G p α hp1 hdeg hb (by omega))
      (minimum_degree_failure_probability_le G p hp0 hp1 hdeg hb5 hb)

end
end HadwigerConstant.IntermediateDensity
