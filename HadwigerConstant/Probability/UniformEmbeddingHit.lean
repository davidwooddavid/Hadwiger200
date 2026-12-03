import HadwigerConstant.Probability.UniformSubset
import HadwigerConstant.Probability.BernoulliObservation

/-!
# Exact all-hit probabilities without replacement

An ordered sample lies entirely in A in exactly the number of injections
into A. Dividing the falling factorials gives a probability at most the
corresponding with-replacement power. No independence of the sampled
vertices is assumed.
-/

namespace HadwigerConstant.Probability
open scoped BigOperators Classical
noncomputable section
universe u v
variable {I : Type u} {V : Type v} [Fintype I] [Fintype V]

lemma finiteUniform_event_card {Ω : Type*} [Fintype Ω]
    (hΩ : 0 < Fintype.card Ω) (E : Set Ω) :
    eventProbability (finiteUniform Ω hΩ) E =
      (((Finset.univ : Finset Ω).filter (fun x => x ∈ E)).card : ℝ)/(Fintype.card Ω : ℝ) := by
  rw [eventProbability, ← expect_indicator, expect_finiteUniform, Finset.sum_boole]

lemma uniformEmbedding_all_mem_exact (h : Fintype.card I ≤ Fintype.card V) (A : Finset V) :
    eventProbability (uniformEmbedding h) {f | ∀ i, f i ∈ A} =
      ((A.card.descFactorial (Fintype.card I) : ℕ) : ℝ)/
        ((Fintype.card V).descFactorial (Fintype.card I) : ℝ) := by
  rw [uniformEmbedding, finiteUniform_event_card, Fintype.card_embedding_eq]
  have hc : ((Finset.univ : Finset (I ↪ V)).filter (fun f => ∀ i, f i ∈ A)).card =
      A.card.descFactorial (Fintype.card I) := by
    calc
      _ = Fintype.card {f : I ↪ V // ∀ i, f i ∈ A} := (Fintype.card_subtype _).symm
      _ = Fintype.card (I ↪ (A : Set V)) := Fintype.card_congr (Equiv.codRestrict I (A : Set V))
      _ = _ := by rw [Fintype.card_embedding_eq]; simp
  apply congrArg (fun x : ℕ => (x : ℝ)/((Fintype.card V).descFactorial (Fintype.card I) : ℝ))
  calc
    _ = ((Finset.univ : Finset (I ↪ V)).filter (fun f => ∀ i, f i ∈ A)).card := by
      congr 1
      ext f
      simp
    _ = _ := hc

lemma descFactorial_power_ratio_bound (a n m : ℕ) (han : a ≤ n) (hmn : m ≤ n) :
    (a.descFactorial m : ℝ)*(n : ℝ)^m ≤ (a : ℝ)^m*(n.descFactorial m : ℝ) := by
  induction m with
  | zero => simp
  | succ m ih =>
    by_cases hma : m ≤ a
    · have hmn' : m ≤ n := by omega
      have hi := ih hmn'
      have hf : ((a-m : ℕ) : ℝ)*(n : ℝ) ≤ (a : ℝ)*((n-m : ℕ) : ℝ) := by
        rw [Nat.cast_sub hma, Nat.cast_sub hmn']
        have haR : (a : ℝ) ≤ n := by exact_mod_cast han
        nlinarith
      rw [Nat.descFactorial_succ, Nat.descFactorial_succ, Nat.cast_mul, Nat.cast_mul, pow_succ, pow_succ]
      calc
        _ = (((a-m : ℕ) : ℝ)*(n : ℝ))*((a.descFactorial m : ℝ)*(n : ℝ)^m) := by ring
        _ ≤ (((a-m : ℕ) : ℝ)*(n : ℝ))*((a : ℝ)^m*(n.descFactorial m : ℝ)) :=
          mul_le_mul_of_nonneg_left hi (by positivity)
        _ ≤ ((a : ℝ)*((n-m : ℕ) : ℝ))*((a : ℝ)^m*(n.descFactorial m : ℝ)) :=
          mul_le_mul_of_nonneg_right hf (by positivity)
        _ = _ := by ring
    · rw [Nat.descFactorial_eq_zero_iff_lt.mpr (by omega : a < m+1)]
      simp only [Nat.cast_zero, zero_mul]
      positivity

lemma uniformEmbedding_all_mem_le_power (h : Fintype.card I ≤ Fintype.card V)
    (hV : 0 < Fintype.card V) (A : Finset V) :
    eventProbability (uniformEmbedding h) {f | ∀ i, f i ∈ A} ≤
      ((A.card : ℝ)/(Fintype.card V : ℝ))^(Fintype.card I) := by
  rw [uniformEmbedding_all_mem_exact, div_pow]
  apply (div_le_div_iff₀ (by exact_mod_cast Nat.descFactorial_pos.mpr h)
    (pow_pos (by exact_mod_cast hV) _)).mpr
  exact descFactorial_power_ratio_bound A.card (Fintype.card V) (Fintype.card I)
    A.card_le_univ h

end
end HadwigerConstant.Probability
