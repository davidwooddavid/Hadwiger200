import HadwigerConstant.Probability.FiniteUnion
import HadwigerConstant.Probability.EventComplement

/-! # An actual supported outcome satisfying two high-probability conclusions -/

namespace HadwigerConstant.Probability
open scoped Classical BigOperators
noncomputable section
universe u

theorem exists_support_inter_of_probability_sum {A : Type u} [Fintype A]
    (p : PMF A) (S T : Set A)
    (hsum : 1 < (p.toOuterMeasure S).toReal + (p.toOuterMeasure T).toReal) :
    ∃ a ∈ p.support, a ∈ S ∧ a ∈ T := by
  let Good : Bool → A → Prop := fun b a => if b then a ∈ S else a ∈ T
  have hS : {a | ¬ Good true a} = Sᶜ := by ext a; simp only [Good, if_true]; rfl
  have hT : {a | ¬ Good false a} = Tᶜ := by ext a; simp only [Good, Bool.false_eq_true, if_false]; rfl
  have hfail : (∑ b : Bool, (p.toOuterMeasure {a | ¬ Good b a}).toReal) < 1 := by
    rw [Fintype.sum_bool, hS, hT, event_complement_probability, event_complement_probability]
    linarith
  obtain ⟨a, ha, hgood⟩ := exists_support_forall_of_sum_failure_lt_one p Good hfail
  exact ⟨a, ha, by simpa only [Good, if_true] using hgood true,
    by simpa only [Good, Bool.false_eq_true, if_false] using hgood false⟩

end
end HadwigerConstant.Probability
