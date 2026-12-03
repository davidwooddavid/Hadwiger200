import HadwigerConstant.Probability.UniformTwoBlocks
import HadwigerConstant.Probability.UniformEmbeddingHit

/-!
# A hit bound for a second disjoint uniformly sampled block

The allowed set may depend on the full first block. Its cardinality is
measured in the original population, and the second block is sampled
uniformly in the actual unused population. This is the conditional
calculation used for nonadjacent suitable pairs in the90t proof.
-/

namespace HadwigerConstant.Probability
open scoped BigOperators Classical
noncomputable section
universe u v w z
variable {I : Type u} {J : Type v} {K : Type w} {V : Type z}
variable [Fintype I] [Fintype J] [Fintype K] [Fintype V]

def unusedPart (f : I ↪ V) (A : Finset V) : Finset ↥(Set.range f)ᶜ :=
  Finset.univ.filter (fun v => v.val ∈ A)

lemma unusedPart_card_le (f : I ↪ V) (A : Finset V) : (unusedPart f A).card ≤ A.card := by
  have hinj : Function.Injective (Subtype.val : ↥(Set.range f)ᶜ → V) := Subtype.val_injective
  rw [← Finset.card_image_of_injective (unusedPart f A) hinj]
  apply Finset.card_le_card
  intro v hv
  obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hv
  exact (Finset.mem_filter.mp hx).2

lemma unused_all_mem_le_power (f : I ↪ V)
    (hJ : Fintype.card J ≤ Fintype.card ↥(Set.range f)ᶜ)
    (hI : Fintype.card I < Fintype.card V) (A : Finset V) :
    eventProbability (uniformEmbedding hJ) {g | ∀ j, (g j).val ∈ A} ≤
      ((A.card : ℝ)/((Fintype.card V-Fintype.card I : ℕ) : ℝ))^(Fintype.card J) := by
  have hcard : Fintype.card ↥(Set.range f)ᶜ = Fintype.card V-Fintype.card I := by
    rw [Fintype.card_compl_set, Fintype.card_range]
  have hn0 : 0 < Fintype.card ↥(Set.range f)ᶜ := by rw [hcard]; omega
  have he : {g : J ↪ ↥(Set.range f)ᶜ | ∀ j, (g j).val ∈ A} =
      {g | ∀ j, g j ∈ unusedPart f A} := by
    ext g
    simp [unusedPart]
  rw [he]
  calc
    _ ≤ (((unusedPart f A).card : ℝ)/(Fintype.card ↥(Set.range f)ᶜ : ℝ))^(Fintype.card J) :=
      uniformEmbedding_all_mem_le_power hJ hn0 _
    _ ≤ ((A.card : ℝ)/(Fintype.card ↥(Set.range f)ᶜ : ℝ))^(Fintype.card J) := by
      apply pow_le_pow_left₀ (by positivity)
      exact div_le_div_of_nonneg_right (by exact_mod_cast unusedPart_card_le f A) (Nat.cast_nonneg _)
    _ = _ := by rw [hcard]

lemma two_block_hit_probability_le (a : I ↪ K) (b : J ↪ K)
    (hab : Disjoint (Set.range a) (Set.range b))
    (hK : Fintype.card K ≤ Fintype.card V) (hI : Fintype.card I < Fintype.card V)
    (Good : (I ↪ V) → Prop) (A : (I ↪ V) → Finset V) (c : ℝ) (hc : 0 ≤ c)
    (hA : ∀ f, Good f →
      (((A f).card : ℝ)/((Fintype.card V-Fintype.card I : ℕ) : ℝ))^(Fintype.card J) ≤ c) :
    eventProbability (uniformEmbedding hK)
      {e | Good (a.trans e) ∧ ∀ j, b.trans e j ∈ A (a.trans e)} ≤ c := by
  rw [eventProbability, ← expect_indicator]
  change expect (uniformEmbedding hK)
    (fun e => @ite ℝ (Good (a.trans e) ∧ ∀ j, b.trans e j ∈ A (a.trans e))
      (Classical.propDecidable _) 1 0) ≤ c
  rw [expect_uniformEmbedding_two_blocks a b hab hK
    (fun f g => @ite ℝ (Good f ∧ ∀ j, g j ∈ A f) (Classical.propDecidable _) 1 0)]
  calc
    _ ≤ expect (uniformEmbedding ((Fintype.card_le_of_embedding a).trans hK)) (fun _ => c) := by
      apply expect_mono
      intro f
      by_cases hf : Good f
      · simp only [hf, true_and]
        have hJ : Fintype.card J ≤ Fintype.card ↥(Set.range f)ᶜ := by
          rw [Fintype.card_compl_set, Fintype.card_range]
          have hh := (Fintype.card_le_of_embedding (twoBlockEmbedding a b hab)).trans hK
          rw [Fintype.card_sum] at hh
          omega
        have hi := (unused_all_mem_le_power f hJ hI (A f)).trans (hA f hf)
        rw [eventProbability, ← expect_indicator] at hi
        convert hi using 1 <;> congr!
      · simp only [hf, false_and, if_false, expect_const]
        exact hc
    _ = c := expect_const _ _

end
end HadwigerConstant.Probability
