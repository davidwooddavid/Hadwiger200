import HadwigerConstant.Probability.UniformFinite
import HadwigerConstant.Probability.FiniteFilter

/-! # The exact conditional law of a finite uniform experiment -/
namespace HadwigerConstant.Probability
open scoped Classical BigOperators
noncomputable section
universe u
variable {A : Type u} [Fintype A]

lemma finiteUniform_indicator_sum (P : A → Prop) [DecidablePred P] (hA : 0 < Fintype.card A) :
    (∑' a : A, Set.indicator {a | P a} (finiteUniform A hA) a) =
      (Fintype.card {a // P a} : ENNReal)*(Fintype.card A : ENNReal)⁻¹ := by
  rw [tsum_fintype]
  simp only [Set.indicator, Set.mem_setOf_eq, finiteUniform_apply,
    Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
  congr 1
  exact_mod_cast (Fintype.card_subtype P).symm

lemma finiteUniform_conditioning (P : A → Prop) [DecidablePred P] (hA : 0 < Fintype.card A)
    (hP : 0 < Fintype.card {a // P a})
    (h : ∃ a ∈ {a | P a}, a ∈ (finiteUniform A hA).support) :
    (finiteUniform {a // P a} hP).map Subtype.val =
      (finiteUniform A hA).filter {a | P a} h := by
  apply PMF.ext
  intro a
  rw [PMF.map_apply, PMF.filter_apply, finiteUniform_indicator_sum]
  by_cases ha : P a
  · let a' : {a // P a} := ⟨a,ha⟩
    have heq (b : {a // P a}) : a = b.val ↔ b = a' := by
      constructor
      · intro hb; exact Subtype.ext hb.symm
      · intro hb; exact congrArg Subtype.val hb.symm
    simp only [heq, finiteUniform_apply]
    rw [Set.indicator_of_mem (show a ∈ {a | P a} from ha), finiteUniform_apply]
    rw [ENNReal.mul_inv (a := (Fintype.card {a // P a} : ENNReal))
      (b := (Fintype.card A : ENNReal)⁻¹) (Or.inl (by exact_mod_cast Nat.ne_of_gt hP)) (Or.inr (by simp)), inv_inv]
    rw [mul_comm (Fintype.card {a // P a} : ENNReal)⁻¹, ← mul_assoc,
      ENNReal.inv_mul_cancel]
    · simp
    · exact_mod_cast Nat.ne_of_gt hA
    · simp
  · have heq (b : {a // P a}) : a ≠ b.val := by
      intro hb; exact ha (hb ▸ b.property)
    simp [heq, ha]

end
end HadwigerConstant.Probability
