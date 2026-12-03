import HadwigerConstant.Nguyen.PaletteRepresentatives

/-! # Extending actual representatives through nested index sets -/

namespace HadwigerConstant.Nguyen

open scoped BigOperators Classical
noncomputable section
universe u

/-- Previously chosen distinct colours are preserved. Each new palette
loses only their actual image before fresh distinct representatives are
chosen. This is used twice after Claim4.11. -/
theorem extend_representatives {I : Type u} [Fintype I] [DecidableEq I]
    (J : Finset I) (L : I → Finset ℕ) (f : ↥J → ℕ) (hf : Function.Injective f)
    (hfL : ∀ j, f j ∈ L j.val)
    (hnew : ∀ i ∉ J, Fintype.card I ≤ (L i).card) :
    ∃ g : I → ℕ, Function.Injective g ∧ (∀ i, g i ∈ L i) ∧ ∀ j : ↥J, g j.val = f j := by
  let K := Finset.univ \ J
  let used := Finset.univ.image f
  have hused : used.card = J.card := by
    rw [Finset.card_image_of_injective _ hf, Finset.card_univ, Fintype.card_coe]
  have hsplit : K.card + J.card = Fintype.card I := by
    simpa only [Finset.card_univ] using Finset.card_sdiff_add_card_eq_card (Finset.subset_univ J)
  let fresh := fun i : ↥K => L i.val \ used
  have hfresh (i : ↥K) : Fintype.card ↥K ≤ (fresh i).card := by
    have hi : i.val ∉ J := (Finset.mem_sdiff.mp i.property).2
    have hsize := hnew i.val hi
    have hcard : (L i.val).card ≤ (L i.val \ used).card + used.card :=
      Finset.card_le_card_sdiff_add_card
    rw [Fintype.card_coe]
    change K.card ≤ (L i.val \ used).card
    omega
  obtain ⟨h, hhInjective, hh⟩ := distinct_representatives_of_card fresh hfresh
  let g : I → ℕ := fun i => if hi : i ∈ J then f ⟨i, hi⟩ else
    h ⟨i, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hi⟩⟩
  have hgJ (j : ↥J) : g j.val = f j := by
    simp only [g, dif_pos j.property]
  have hgK (i : ↥K) : g i.val = h i := by
    simp only [g, dif_neg (Finset.mem_sdiff.mp i.property).2]
  have hgL (i : I) : g i ∈ L i := by
    by_cases hi : i ∈ J
    · rw [hgJ ⟨i, hi⟩]
      exact hfL ⟨i, hi⟩
    · let j : ↥K := ⟨i, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hi⟩⟩
      rw [hgK j]
      exact (Finset.mem_sdiff.mp (hh j)).1
  have hcross (i : ↥J) (j : ↥K) : g i.val ≠ g j.val := by
    rw [hgJ, hgK]
    intro heq
    have hnot := (Finset.mem_sdiff.mp (hh j)).2
    exact hnot (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, heq⟩)
  have hInjective : Function.Injective g := by
    intro i j heq
    by_cases hi : i ∈ J
    · by_cases hj : j ∈ J
      · have hsub : (⟨i, hi⟩ : ↥J) = ⟨j, hj⟩ := hf (by
          simpa only [hgJ ⟨i, hi⟩, hgJ ⟨j, hj⟩] using heq)
        exact congrArg Subtype.val hsub
      · exact False.elim (hcross ⟨i, hi⟩ ⟨j, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hj⟩⟩ heq)
    · by_cases hj : j ∈ J
      · exact False.elim (hcross ⟨j, hj⟩ ⟨i, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hi⟩⟩ heq.symm)
      · let i' : ↥K := ⟨i, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hi⟩⟩
        let j' : ↥K := ⟨j, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hj⟩⟩
        have hsub : i' = j' := hhInjective ((hgK i').symm.trans (heq.trans (hgK j')))
        exact congrArg Subtype.val hsub
  exact ⟨g, hInjective, hgL, hgJ⟩

/-- The same extension with both the old and final index domains given
as literal finite subsets of one ambient type. -/
theorem extend_subset_representatives {I : Type u} [DecidableEq I]
    (S J : Finset I) (_hJS : J ⊆ S) (L : I → Finset ℕ)
    (f : ↥J → ℕ) (hf : Function.Injective f) (hfL : ∀ j, f j ∈ L j.val)
    (hnew : ∀ i ∈ S, i ∉ J → S.card ≤ (L i).card) :
    ∃ g : ↥S → ℕ, Function.Injective g ∧ ∀ i, g i ∈ L i.val := by
  let K := S.attach.filter (fun i => i.val ∈ J)
  let e : ↥K → ↥J := fun i => ⟨i.val.val, (Finset.mem_filter.mp i.property).2⟩
  have he : Function.Injective e := by
    intro i j h
    apply Subtype.ext
    apply Subtype.ext
    exact congrArg (fun z : ↥J => z.val) h
  have hKmem (i : ↥S) : i ∈ K ↔ i.val ∈ J := by simp [K]
  obtain ⟨g, hg, hgL, _⟩ := extend_representatives K (fun i : ↥S => L i.val)
    (f ∘ e) (hf.comp he) (fun i => hfL (e i)) (by
      intro i hi
      rw [Fintype.card_coe]
      exact hnew i.val i.property (fun h => hi ((hKmem i).mpr h)))
  exact ⟨g, hg, hgL⟩

end
end HadwigerConstant.Nguyen
