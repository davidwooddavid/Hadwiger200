import Mathlib.Data.Fintype.Card

/-! # Strict improvement of an actual finite predicate count -/
set_option autoImplicit false
namespace HadwigerConstant.Combinatorics
open scoped Classical
universe u

lemma strict_filter_count {I : Type u} [Fintype I] (P Q : I → Prop)
    (hmono : ∀ i, P i → Q i) (hextra : ∃ i, ¬ P i ∧ Q i) :
    (Finset.univ.filter P).card < (Finset.univ.filter Q).card := by
  apply Finset.card_lt_card
  apply Finset.ssubset_iff_subset_ne.mpr
  refine ⟨?_, ?_⟩
  · intro i hi
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmono i (Finset.mem_filter.mp hi).2⟩
  · intro heq
    obtain ⟨i, hnot, hyes⟩ := hextra
    have hiQ : i ∈ Finset.univ.filter Q := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hyes⟩
    exact hnot (Finset.mem_filter.mp (heq.symm ▸ hiQ)).2

end HadwigerConstant.Combinatorics
