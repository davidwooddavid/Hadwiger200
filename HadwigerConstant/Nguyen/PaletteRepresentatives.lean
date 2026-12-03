import HadwigerConstant.Nguyen.ForbiddenPalette

/-! # Actual representative colours for Nguyen's later steps -/

namespace HadwigerConstant.Nguyen

open scoped BigOperators Classical

noncomputable section

universe u v

/-- The overlap argument colours all parts with one fewer colour than
their number. Unlike the earlier drop step, no part is omitted. -/
theorem colour_all_saving_one {I : Type u} [Fintype I] [DecidableEq I]
    (C : Finset ℕ) (L : I → Finset ℕ) (hLC : ∀ i, L i ⊆ C)
    (hL : ∀ i, (L i).Nonempty) (hsum : C.card < ∑ i, (L i).card) :
    ∃ f : I → ℕ, (∀ i, f i ∈ L i) ∧ (Finset.univ.image f).card ≤ Fintype.card I - 1 := by
  obtain ⟨i, j, hij, c, hci, hcj⟩ := exists_common_colour_of_sum_card_gt C L hLC hsum
  let f : I → ℕ := fun a => if a = i ∨ a = j then c else (hL a).choose
  have hf (a : I) : f a ∈ L a := by
    by_cases hai : a = i
    · subst a
      simpa only [f, true_or, if_true] using hci
    · by_cases haj : a = j
      · subst a
        simpa only [f, or_true, if_true] using hcj
      · simpa only [f, hai, haj, or_self, if_false] using (hL a).choose_spec
  refine ⟨f, hf, ?_⟩
  simpa only [Finset.card_univ] using image_card_le_sub_one_of_equal_pair Finset.univ f i j
    (Finset.mem_univ _) (Finset.mem_univ _) hij (by simp [f])

/-- A family of at most N parts, each with at least N available colours,
has actual distinct representatives. This is the finite greedy selection
used in Nguyen Claims4.9 and4.11. -/
theorem distinct_representatives_of_card {I : Type u} [Fintype I] [DecidableEq I]
    (L : I → Finset ℕ) (hL : ∀ i, Fintype.card I ≤ (L i).card) :
    ∃ f : I → ℕ, Function.Injective f ∧ ∀ i, f i ∈ L i := by
  apply (Finset.all_card_le_biUnion_card_iff_existsInjective' L).mp
  intro S
  rcases S.eq_empty_or_nonempty with hS | hS
  · simp [hS]
  · obtain ⟨i, hi⟩ := hS
    exact (Finset.card_le_univ S).trans ((hL i).trans (Finset.card_le_card (by
      intro c hc
      exact Finset.mem_biUnion.mpr ⟨i, hi, hc⟩)))

end
end HadwigerConstant.Nguyen
