import HadwigerConstant.Probability.PermutationTail
import HadwigerConstant.Probability.PermutationSubset
import HadwigerConstant.Probability.UniformSubsetTransport
import HadwigerConstant.Probability.BernoulliObservation

/-! # The paper's exact hypergeometric inequality for native uniform subsets -/
namespace HadwigerConstant.Probability
open scoped Classical
noncomputable section
universe u v

lemma eventProbability_map {A : Type u} {B : Type v}
    (p : PMF A) (f : A → B) (E : Set B) :
    eventProbability (p.map f) E = eventProbability p (f ⁻¹' E) := by
  unfold eventProbability
  rw [PMF.toOuterMeasure_map_apply]

namespace Hypergeometric

lemma fin_uniformSubset_lower_tail (N m : ℕ) (hm : m ≤ N) (hpos : 1 ≤ m)
    (A : Finset (Fin N)) (a : ℝ) (ha : 0 ≤ a) :
    eventProbability (uniformSubset m (by simpa only [Fintype.card_fin] using hm))
      {S | ((S.val ∩ A).card : ℝ) ≤ (m : ℝ)*(A.card : ℝ)/(N : ℝ)-a} ≤
      Real.exp (-2*a^2/(m : ℝ)) := by
  have h := prefix_lower_tail N m hm hpos A a ha
  rw [expect_prefix_count hm A] at h
  rw [← uniformPermutation_map_selected hm, eventProbability_map]
  convert h using 1
  congr 1
  ext σ
  simp only [Set.mem_preimage, Set.mem_setOf_eq, selectedSubset, count_eq_card,
    Finset.inter_comm]

end Hypergeometric

/-- Lemma `pre:hypergeometric` for the actual uniform m-subset law. -/
theorem uniformSubset_lower_tail {V : Type u} [Fintype V]
    (m : ℕ) (hm : m ≤ Fintype.card V) (hpos : 1 ≤ m)
    (A : Finset V) (a : ℝ) (ha : 0 ≤ a) :
    eventProbability (uniformSubset m hm)
      {S | ((S.val ∩ A).card : ℝ) ≤
        (m : ℝ)*(A.card : ℝ)/(Fintype.card V : ℝ)-a} ≤
      Real.exp (-2*a^2/(m : ℝ)) := by
  let e := Fintype.equivFin V
  have h := Hypergeometric.fin_uniformSubset_lower_tail (Fintype.card V) m hm hpos
    (A.map e.toEmbedding) a ha
  have he := uniformSubset_map_equiv e m hm
  rw [← he, eventProbability_map] at h
  convert h using 1
  congr 1
  ext S
  change ((S.val ∩ A).card : ℝ) ≤ _ ↔
    (((S.val.map e.toEmbedding) ∩ A.map e.toEmbedding).card : ℝ) ≤ _
  rw [← Finset.map_inter, Finset.card_map, Finset.card_map]

/-- The exact one-sided statement with its actual expectation, as printed in
Lemma `pre:hypergeometric`. -/
theorem uniformSubset_lower_tail_expectation {V : Type u} [Fintype V]
    (m : ℕ) (hm : m ≤ Fintype.card V) (hpos : 1 ≤ m)
    (A : Finset V) (a : ℝ) (ha : 0 ≤ a) :
    eventProbability (uniformSubset m hm)
      {S | ((S.val ∩ A).card : ℝ) ≤
        expect (uniformSubset m hm) (fun T => ((T.val ∩ A).card : ℝ))-a} ≤
      Real.exp (-2*a^2/(m : ℝ)) := by
  rw [expect_uniformSubset_inter_card]
  exact uniformSubset_lower_tail m hm hpos A a ha

end
end HadwigerConstant.Probability
