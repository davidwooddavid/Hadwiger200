import Mathlib.Combinatorics.Hall.Basic

/-! # Distinct representatives for uniformly large finite candidate sets -/

set_option autoImplicit false
namespace HadwigerConstant.Combinatorics
open scoped Classical
universe u v

/-- The finite greedy representative principle. The uniform lower bound
implies every Hall subfamily inequality by choosing one member. -/
theorem distinct_representatives {I : Type u} {V : Type v} [Fintype I]
    (C : I → Finset V) (hC : ∀ i, Fintype.card I ≤ (C i).card) :
    ∃ f : I → V, Function.Injective f ∧ ∀ i, f i ∈ C i := by
  classical
  apply (Finset.all_card_le_biUnion_card_iff_exists_injective C).mp
  intro S
  by_cases hS : S.Nonempty
  · obtain ⟨i, hi⟩ := hS
    exact (Finset.card_le_univ S).trans ((hC i).trans
      (Finset.card_le_card (Finset.subset_biUnion_of_mem C hi)))
  · simp only [Finset.not_nonempty_iff_eq_empty.mp hS, Finset.card_empty, Nat.zero_le]

end HadwigerConstant.Combinatorics
