import HadwigerConstant.Probability.FiniteUnion
import HadwigerConstant.Probability.EventComplement

/-! # A quantitative simultaneous-success union bound -/

namespace HadwigerConstant.Probability
open scoped Classical BigOperators
noncomputable section
universe u v

theorem finite_simultaneous_success {A : Type u} [Fintype A]
    {I : Type v} [Fintype I] (p : PMF A) (Good : I → A → Prop) (eps : ℝ)
    (h : ∀ i, (p.toOuterMeasure {a | ¬ Good i a}).toReal ≤ eps) :
    1 - (Fintype.card I : ℝ) * eps ≤ (p.toOuterMeasure {a | ∀ i, Good i a}).toReal := by
  have hu := finite_union_probability_le p (fun i => {a | ¬ Good i a})
  have hsum : (∑ i, (p.toOuterMeasure {a | ¬ Good i a}).toReal) ≤
      (Fintype.card I : ℝ) * eps := by
    calc
      _ ≤ ∑ _i : I, eps := Finset.sum_le_sum (fun i _ => h i)
      _ = _ := by simp [nsmul_eq_mul]
  have hset : {a | ∀ i, Good i a} = (⋃ i, {a | ¬ Good i a})ᶜ := by
    ext a
    simp
  rw [hset, event_complement_probability]
  linarith

end
end HadwigerConstant.Probability
