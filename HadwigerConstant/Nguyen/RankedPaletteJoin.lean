import Mathlib

/-! Join the actual colours chosen for the two complementary families
in the easy branch of Nguyen Claim4.11. -/

set_option autoImplicit false
namespace HadwigerConstant.Nguyen
universe u

/-- Combining two injective representative maps with disjoint images
retains every original class and every actual list-membership witness. -/
theorem join_partition_representatives {I : Type u} (P : I → Prop) [DecidablePred P]
    (L : I → Finset ℕ)
    (f : {i // P i} → ℕ) (hf : Function.Injective f) (hfm : ∀ i, f i ∈ L i.val)
    (g : {i // ¬ P i} → ℕ) (hg : Function.Injective g) (hgm : ∀ i, g i ∈ L i.val)
    (hcross : ∀ i j, f i ≠ g j) :
    ∃ h : I → ℕ, Function.Injective h ∧ ∀ i, h i ∈ L i := by
  let h (i : I) : ℕ := if hi : P i then f ⟨i, hi⟩ else g ⟨i, hi⟩
  refine ⟨h, ?_, ?_⟩
  · intro i j heq
    by_cases hi : P i
    · by_cases hj : P j
      · have heqf : f ⟨i, hi⟩ = f ⟨j, hj⟩ := by simpa only [h, dif_pos hi, dif_pos hj] using heq
        exact congrArg Subtype.val (hf heqf)
      · exact (hcross ⟨i, hi⟩ ⟨j, hj⟩ (by simpa only [h, dif_pos hi, dif_neg hj] using heq)).elim
    · by_cases hj : P j
      · exact (hcross ⟨j, hj⟩ ⟨i, hi⟩ (by simpa only [h, dif_neg hi, dif_pos hj] using heq.symm)).elim
      · have heqg : g ⟨i, hi⟩ = g ⟨j, hj⟩ := by simpa only [h, dif_neg hi, dif_neg hj] using heq
        exact congrArg Subtype.val (hg heqg)
  · intro i
    by_cases hi : P i
    · simpa only [h, dif_pos hi] using hfm ⟨i, hi⟩
    · simpa only [h, dif_neg hi] using hgm ⟨i, hi⟩

end HadwigerConstant.Nguyen
