import HadwigerConstant.Probability.UniformFinite
import HadwigerConstant.Probability.BernoulliObservation

/-!
# Passing from a uniform conditional event back to the original law

The joint event is no more likely than its conditional event. The proof
uses exact finite cardinalities, including the entire containing-vertex
subtype used in the partition argument.
-/

set_option autoImplicit false
namespace HadwigerConstant.Probability
open scoped Classical
noncomputable section
universe u
variable {A : Type u} [Fintype A]

theorem finiteUniform_event_probability (hA : 0 < Fintype.card A) (E : Set A) :
    eventProbability (finiteUniform A hA) E = (Fintype.card E : ℝ) / Fintype.card A := by
  rw [eventProbability, ← expect_indicator, expect_finiteUniform]
  simp only [Finset.sum_boole, ← Fintype.card_subtype]

theorem uniform_joint_le_restricted (P : A → Prop) (E : Set A)
    (hA : 0 < Fintype.card A) (hP : 0 < Fintype.card {a // P a}) :
    eventProbability (finiteUniform A hA) {a | P a ∧ a ∈ E} ≤
      eventProbability (finiteUniform {a // P a} hP) (Subtype.val ⁻¹' E) := by
  rw [finiteUniform_event_probability, finiteUniform_event_probability]
  let e : ({a : A | P a ∧ a ∈ E} : Set A) ≃
      (Subtype.val ⁻¹' E : Set {a : A // P a}) := {
    toFun := fun a => ⟨⟨a.val, a.property.1⟩, a.property.2⟩
    invFun := fun a => ⟨a.val.val, ⟨a.val.property, a.property⟩⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl
  }
  simp only [← Nat.card_eq_fintype_card]
  rw [Nat.card_congr e]
  have hcard : Fintype.card {a // P a} ≤ Fintype.card A :=
    Fintype.card_le_of_injective Subtype.val Subtype.val_injective
  apply div_le_div_of_nonneg_left (Nat.cast_nonneg _)
  · simpa only [← Nat.card_eq_fintype_card] using (Nat.cast_pos (α := ℝ).mpr hP)
  · simpa only [← Nat.card_eq_fintype_card] using (Nat.cast_le (α := ℝ).mpr hcard)

end
end HadwigerConstant.Probability
