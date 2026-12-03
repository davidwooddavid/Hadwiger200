import HadwigerConstant.Probability.PermutationPrefix

/-! # The exact width-one range in one sampling exposure -/
set_option autoImplicit false
namespace HadwigerConstant.Probability.Hypergeometric
open scoped BigOperators Classical
noncomputable section
universe u
variable {α : Type u} [DecidableEq α]

lemma swap_image_of_both_mem (C : Finset α) (a p : α) (ha : a ∈ C) (hp : p ∈ C) :
    C.image (Equiv.swap a p) = C := by
  apply Finset.eq_of_subset_of_card_le
  · intro x hx
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
    by_cases hya : y = a
    · subst y
      simpa only [Equiv.swap_apply_left] using hp
    · by_cases hyp : y = p
      · subst y
        simpa only [Equiv.swap_apply_right] using ha
      · simpa only [Equiv.swap_apply_of_ne_of_ne hya hyp] using hy
  · rw [Finset.card_image_of_injective _ (Equiv.swap a p).injective]

lemma swap_image_of_not_mem (C : Finset α) (a p : α) (ha : a ∈ C) (hp : p ∉ C) :
    C.image (Equiv.swap a p) = insert p (C.erase a) := by
  have hrest : (C.erase a).image (Equiv.swap a p) = C.erase a := by
    have hh : ∀ x ∈ C.erase a, Equiv.swap a p x = id x := by
      intro x hx
      have hxa := (Finset.mem_erase.mp hx).1
      have hxp : x ≠ p := fun he => hp (he ▸ Finset.mem_of_mem_erase hx)
      exact Equiv.swap_apply_of_ne_of_ne hxa hxp
    simpa only [Finset.image_id] using Finset.image_congr hh
  calc
    _ = (insert a (C.erase a)).image (Equiv.swap a p) := by rw [Finset.insert_erase ha]
    _ = _ := by rw [Finset.image_insert, Equiv.swap_apply_left, hrest]

/-- With a selected centre a, changing its swapped-in value can add
only zero or one marked element to the common erased-centre count. -/
lemma swap_marked_range (A C : Finset α) (a p : α) (ha : a ∈ C) :
    (A ∩ C.erase a).card ≤ (A ∩ C.image (Equiv.swap a p)).card ∧
      (A ∩ C.image (Equiv.swap a p)).card ≤ (A ∩ C.erase a).card+1 := by
  by_cases hp : p ∈ C
  · rw [swap_image_of_both_mem C a p ha hp]
    have hsub : A ∩ C.erase a ⊆ A ∩ C := Finset.inter_subset_inter_left (Finset.erase_subset _ _)
    have heq : A ∩ C = insert a (A ∩ C.erase a) ∨ A ∩ C = A ∩ C.erase a := by
      by_cases haA : a ∈ A
      · left
        ext x
        simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_erase]
        constructor
        · rintro ⟨hxA, hxC⟩
          by_cases hxa : x = a
          · exact Or.inl hxa
          · exact Or.inr ⟨hxA, hxa, hxC⟩
        · rintro (rfl | ⟨hxA, _, hxC⟩)
          · exact ⟨haA, ha⟩
          · exact ⟨hxA, hxC⟩
      · right
        ext x
        simp only [Finset.mem_inter, Finset.mem_erase]
        constructor
        · rintro ⟨hxA, hxC⟩
          exact ⟨hxA, fun he => haA (he ▸ hxA), hxC⟩
        · rintro ⟨hxA, _, hxC⟩
          exact ⟨hxA, hxC⟩
    refine ⟨Finset.card_le_card hsub, ?_⟩
    rcases heq with he | he
    · rw [he]
      exact Finset.card_insert_le _ _
    · rw [he]
      omega
  · rw [swap_image_of_not_mem C a p ha hp]
    have hsub : A ∩ C.erase a ⊆ A ∩ insert p (C.erase a) :=
      Finset.inter_subset_inter_left (Finset.subset_insert _ _)
    have hupper : A ∩ insert p (C.erase a) ⊆ insert p (A ∩ C.erase a) := by
      intro x hx
      obtain ⟨hxA, hx⟩ := Finset.mem_inter.mp hx
      rcases Finset.mem_insert.mp hx with h | h
      · exact Finset.mem_insert.mpr (Or.inl h)
      · exact Finset.mem_insert_of_mem (Finset.mem_inter.mpr ⟨hxA, h⟩)
    exact ⟨Finset.card_le_card hsub, (Finset.card_le_card hupper).trans (Finset.card_insert_le _ _)⟩

end
end HadwigerConstant.Probability.Hypergeometric
