import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Sort
import Mathlib.Tactic

/-! # At most two nonconsecutive positions among1,2,3,4 -/
set_option autoImplicit false
namespace HadwigerConstant.Combinatorics

lemma four_positions_card_le_two (S : Finset ℕ)
    (hbound : ∀ n ∈ S, 1 ≤ n ∧ n ≤ 4)
    (hgap : ∀ n ∈ S, n + 1 ∉ S) : S.card ≤ 2 := by
  let f : ℕ → Bool := fun n => decide (n ≤ 2)
  have hinj : Set.InjOn f S := by
    intro n hn m hm hnm
    obtain ⟨hn1, hn4⟩ := hbound n hn
    obtain ⟨hm1, hm4⟩ := hbound m hm
    have hgroup : (n ≤ 2 ↔ m ≤ 2) := by
      by_cases hn2 : n ≤ 2
      · by_cases hm2 : m ≤ 2
        · simp only [hn2, hm2]
        · simp [f, hn2, hm2] at hnm
      · by_cases hm2 : m ≤ 2
        · simp [f, hn2, hm2] at hnm
        · simp only [hn2, hm2]
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hmn : m = n + 1 := by omega
      exact hgap n hn (hmn ▸ hm)
    · have hnm' : n = m + 1 := by omega
      exact hgap m hm (hnm' ▸ hn)
  have hc : (S.image f).card ≤ (Finset.univ : Finset Bool).card := Finset.card_le_card (Finset.subset_univ _)
  rw [Finset.card_image_of_injOn hinj] at hc
  exact hc

end HadwigerConstant.Combinatorics
