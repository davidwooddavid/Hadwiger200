import HadwigerConstant.IntermediateDensity.UnsuitableDefinitions
import HadwigerConstant.Probability.FiniteUnion

/-! # The uncovered-vertex part of the unsuitable-block probability -/
namespace HadwigerConstant.IntermediateDensity
open scoped Classical BigOperators
noncomputable section
universe u
variable {V : Type u} [Fintype V]
open Probability

/-- The graph's literal pointwise minimum-degree assumption in Lemma 12.2. -/
def MinDegreeProportion (G : SimpleGraph V) (p : ℝ) : Prop :=
  ∀ v, p*(Fintype.card V : ℝ) ≤ ((Finset.univ.filter (G.Adj v)).card : ℝ)

lemma probability_mono {Ω : Type*} [Fintype Ω] (P : PMF Ω) (A B : Set Ω)
    (h : A ⊆ B) : eventProbability P A ≤ eventProbability P B := by
  rw [eventProbability, eventProbability, ← expect_indicator, ← expect_indicator]
  apply expect_mono
  intro ω
  by_cases ha : ω ∈ A
  · simp [ha,h ha]
  · simp only [ha, if_false]
    split_ifs <;> norm_num

lemma markov_probability_le {Ω : Type*} [Fintype Ω] (P : PMF Ω) (F : Ω → ℝ)
    (hF : ∀ ω, 0 ≤ F ω) (c : ℝ) (hc : 0 < c) :
    eventProbability P {ω | c < F ω} ≤ expect P F / c := by
  apply (le_div_iff₀ hc).mpr
  rw [mul_comm, eventProbability, ← expect_indicator, ← expect_const_mul]
  apply expect_mono
  intro ω
  by_cases h : c < F ω
  · simpa only [Set.mem_setOf_eq,h,if_true,mul_one] using h.le
  · simpa only [Set.mem_setOf_eq,h,if_false,mul_zero] using hF ω

lemma no_neighbour_probability_le (G : SimpleGraph V) (p : ℝ)
    (_hp : p ≤ 1) (hdeg : MinDegreeProportion G p)
    {b : ℕ} (hb : b ≤ Fintype.card V) (hV : 0 < Fintype.card V) (v : V) :
    eventProbability (uniformEmbedding (by simpa only [Fintype.card_fin] using hb))
      {f : Fin b ↪ V | v ∈ uncovered G (embeddingSet f)} ≤ (1-p)^b := by
  let A := Finset.univ.filter (fun w => ¬G.Adj v w)
  have he : {f : Fin b ↪ V | v ∈ uncovered G (embeddingSet f)} =
      {f | ∀ i, f i ∈ A} := by
    ext f
    simp [mem_uncovered_embedding,A]
  rw [he]
  have h := uniformEmbedding_all_mem_le_power
    (by simpa only [Fintype.card_fin] using hb : Fintype.card (Fin b) ≤ Fintype.card V) hV A
  have hc : (Finset.univ.filter (G.Adj v)).card+A.card = Fintype.card V := by
    simpa only [A,Finset.card_univ] using
      Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset V)) (G.Adj v)
  have hbase : (A.card : ℝ)/(Fintype.card V : ℝ) ≤ 1-p := by
    apply (div_le_iff₀ (by exact_mod_cast hV)).mpr
    have hd := hdeg v
    have hcr : ((Finset.univ.filter (G.Adj v)).card : ℝ)+(A.card : ℝ) =
        (Fintype.card V : ℝ) := by exact_mod_cast hc
    nlinarith
  calc
    _ ≤ ((A.card : ℝ)/(Fintype.card V : ℝ))^b := by
      simpa only [Fintype.card_fin] using h
    _ ≤ (1-p)^b := pow_le_pow_left₀ (by positivity) hbase _

lemma expected_uncovered_le (G : SimpleGraph V) (p : ℝ)
    (hp : p ≤ 1) (hdeg : MinDegreeProportion G p)
    {b : ℕ} (hb : b ≤ Fintype.card V) (hV : 0 < Fintype.card V) :
    expect (uniformEmbedding (by simpa only [Fintype.card_fin] using hb))
      (fun f : Fin b ↪ V => ((uncovered G (embeddingSet f)).card : ℝ)) ≤
      (Fintype.card V : ℝ)*(1-p)^b := by
  have he (f : Fin b ↪ V) : ((uncovered G (embeddingSet f)).card : ℝ) =
      ∑ v : V, if v ∈ uncovered G (embeddingSet f) then (1 : ℝ) else 0 := by
    simp only [uncovered, Finset.card_filter, Nat.cast_sum, Nat.cast_ite,
      Nat.cast_one, Nat.cast_zero, Finset.mem_filter, Finset.mem_univ, true_and]
  simp_rw [he]
  rw [expect_fintype_sum]
  calc
    _ ≤ ∑ _v : V, (1-p)^b := by
      apply Finset.sum_le_sum
      intro v _
      have hi := no_neighbour_probability_le G p hp hdeg hb hV v
      rw [eventProbability, ← expect_indicator] at hi
      convert hi using 1 <;> congr!
    _ = _ := by simp

/-- The exact Markov summand exp(α)(1-p)^b in the manuscript. -/
theorem uncovered_failure_probability_le (G : SimpleGraph V) (p α : ℝ)
    (hp : p ≤ 1) (hdeg : MinDegreeProportion G p)
    {b : ℕ} (hb : b ≤ Fintype.card V) (hV : 0 < Fintype.card V) :
    eventProbability (uniformEmbedding (by simpa only [Fintype.card_fin] using hb))
      {f : Fin b ↪ V | (Fintype.card V : ℝ)*Real.exp (-α) <
        ((uncovered G (embeddingSet f)).card : ℝ)} ≤ Real.exp α*(1-p)^b := by
  have hN : (0 : ℝ) < Fintype.card V := by exact_mod_cast hV
  calc
    _ ≤ expect (uniformEmbedding (by simpa only [Fintype.card_fin] using hb))
        (fun f : Fin b ↪ V => ((uncovered G (embeddingSet f)).card : ℝ)) /
          ((Fintype.card V : ℝ)*Real.exp (-α)) :=
      markov_probability_le _ _ (by intro f; positivity) _ (by positivity)
    _ ≤ ((Fintype.card V : ℝ)*(1-p)^b)/
          ((Fintype.card V : ℝ)*Real.exp (-α)) := by
      exact div_le_div_of_nonneg_right (expected_uncovered_le G p hp hdeg hb hV) (by positivity)
    _ = Real.exp α*(1-p)^b := by
      rw [Real.exp_neg]
      field_simp

end
end HadwigerConstant.IntermediateDensity
