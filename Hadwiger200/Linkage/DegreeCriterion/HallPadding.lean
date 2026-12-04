import Mathlib.Combinatorics.Hall.Basic
import Mathlib.Tactic

/-! # Actual finite partial matchings from Hall's theorem with dummy vertices

This supplies the König-deficiency step in KKY Lemma3.1 using the
equivalent finite Hall formulation. All returned neighbours are actual.
-/
set_option autoImplicit false
namespace HadwigerConstant.Linkage.DegreeCriterion
open scoped Classical
universe u v
variable {I : Type u} {R : Type v} [Fintype I] [DecidableEq I] [Fintype R] [DecidableEq R]

/-- If adding d shared dummy candidates satisfies Hall, there is an
actual allowed matching leaving at most d left vertices unmatched. -/
theorem partial_matching_of_padded_hall (C : I → Finset R) (d : ℕ)
    (hHall : ∀ D : Finset I, D.card ≤ (D.biUnion C).card + d) :
    ∃ (S : Finset I) (f : S → R), Function.Injective f ∧ (∀ i, f i ∈ C i.val) ∧
      Fintype.card I ≤ S.card + d := by
  let aug : I → Finset (R ⊕ Fin d) := fun i =>
    (C i).image Sum.inl ∪ (Finset.univ : Finset (Fin d)).image Sum.inr
  have hHallAug (D : Finset I) : D.card ≤ (D.biUnion aug).card := by
    by_cases hD : D.Nonempty
    · have heq : D.biUnion aug = (D.biUnion C).image Sum.inl ∪
          (Finset.univ : Finset (Fin d)).image Sum.inr := by
        obtain ⟨i0, hi0⟩ := hD
        ext z
        cases z with
        | inl r =>
          simp only [Finset.mem_biUnion, aug, Finset.mem_union, Finset.mem_image,
            Finset.mem_univ, true_and, Sum.inl.injEq, Sum.inr_ne_inl]
          aesop
        | inr x =>
          constructor
          · intro _
            exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨x, Finset.mem_univ _, rfl⟩)
          · intro _
            exact Finset.mem_biUnion.mpr ⟨i0, hi0,
              Finset.mem_union_right _ (Finset.mem_image.mpr ⟨x, Finset.mem_univ _, rfl⟩)⟩
      have hdisj : Disjoint ((D.biUnion C).image (Sum.inl : R → R ⊕ Fin d))
          ((Finset.univ : Finset (Fin d)).image Sum.inr) := by
        apply Finset.disjoint_left.mpr
        intro z hzL hzR
        obtain ⟨r, hr, hzL⟩ := Finset.mem_image.mp hzL
        obtain ⟨x, hx, hzR⟩ := Finset.mem_image.mp hzR
        exact Sum.inl_ne_inr (hzL.trans hzR.symm)
      rw [heq, Finset.card_union_of_disjoint hdisj,
        Finset.card_image_of_injective _ (fun _ _ h => Sum.inl.inj h),
        Finset.card_image_of_injective _ (fun _ _ h => Sum.inr.inj h),
        Finset.card_univ, Fintype.card_fin]
      exact hHall D
    · have hDe : D = ∅ := Finset.not_nonempty_iff_eq_empty.mp hD
      simp only [hDe, Finset.card_empty, Nat.zero_le]
  obtain ⟨f, hfi, hf⟩ := (Finset.all_card_le_biUnion_card_iff_exists_injective aug).mp hHallAug
  let S : Finset I := Finset.univ.filter (fun i => ∃ r : R, f i = Sum.inl r)
  let F (i : S) : R := Classical.choose ((Finset.mem_filter.mp i.property).2)
  have hF (i : S) : f i.val = Sum.inl (F i) := Classical.choose_spec ((Finset.mem_filter.mp i.property).2)
  have hFi : Function.Injective F := by
    intro a b hab
    apply Subtype.ext
    apply hfi
    exact (hF a).trans ((congrArg Sum.inl hab).trans (hF b).symm)
  have hFallowed (i : S) : F i ∈ C i.val := by
    have hh := hf i.val
    rw [hF i] at hh
    simpa [aug] using hh
  let T : Finset I := Finset.univ \ S
  have hRight (i : T) : ∃ x : Fin d, f i.val = Sum.inr x := by
    cases h : f i.val with
    | inl r =>
      have hiS : i.val ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, r, h⟩
      exact ((Finset.mem_sdiff.mp i.property).2 hiS).elim
    | inr x => exact ⟨x, rfl⟩
  let D (i : T) : Fin d := Classical.choose (hRight i)
  have hD (i : T) : f i.val = Sum.inr (D i) := Classical.choose_spec (hRight i)
  have hDi : Function.Injective D := by
    intro a b hab
    apply Subtype.ext
    apply hfi
    exact (hD a).trans ((congrArg Sum.inr hab).trans (hD b).symm)
  have hTc : T.card ≤ d := by
    simpa only [Fintype.card_coe, Fintype.card_fin] using Fintype.card_le_of_injective D hDi
  have hsplit := Finset.card_sdiff_add_card_inter (Finset.univ : Finset I) S
  simp only [Finset.univ_inter, Finset.card_univ] at hsplit
  change T.card + S.card = Fintype.card I at hsplit
  exact ⟨S, F, hFi, hFallowed, by omega⟩

end HadwigerConstant.Linkage.DegreeCriterion
