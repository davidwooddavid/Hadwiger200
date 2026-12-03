import HadwigerConstant.Nguyen.NonminimumParts
import HadwigerConstant.Nguyen.PaintDistinctParts

/-! # Nguyen Claim4.9 with literal distinct colours and vertex extensions -/

namespace HadwigerConstant.Nguyen

open Graph Extraction
open scoped BigOperators Classical
noncomputable section

universe u
variable {V : Type u} [DecidableEq V] {G : SimpleGraph V} {C : Finset ℕ}
  {U : Finset V} {k m : ℕ} {D : ChromaticContext G C U k m}

/-- The third actual colouring step, including the chosen part colours.
Those choices make the per-original-class bounds verifiable. -/
structure ThirdStage (M : MaximalStage D) where
  assignment : M.NonminimumIndex → ℕ
  injective : Function.Injective assignment
  colour : V → ℕ
  proper : IsPartialColoring G (fun _ => C) (M.S2 ∪ M.P3) colour
  old_fixed : ∀ v ∈ M.S2, colour v = M.c2 v
  forbidden : ∀ v ∈ M.P3, colour v ∉ D.template.forbidden v
  on_part : ∀ z, ∀ v ∈ M.nonminimumPart z, colour v = assignment z

/-- The whole Claim4.9 construction. Actual old colours outside each
part's original independent class and all actual forbidden colours are
excluded before distinct representative colours are selected. -/
theorem exists_third_stage (M : MaximalStage D) : Nonempty (ThirdStage M) := by
  let L := fun z : M.NonminimumIndex => allowedPalette
    (C \ (M.S2 \ D.originalClass z.1.val).image M.c2)
    D.template.forbidden (M.nonminimumPart z)
  obtain ⟨f, hfInjective, hf⟩ := distinct_representatives_of_card L (fun z => by
    rw [M.nonminimum_index_card]
    exact M.nonminimum_palette_card z)
  have hIndependent (z : M.NonminimumIndex) (_ : z ∈ Finset.univ) :
      G.IsIndepSet ((M.nonminimumPart z : Finset V) : Set V) := by
    apply G.isIndepSet_iff.mpr
    intro v hv w hw hne
    exact G.isIndepSet_iff.mp (D.original_independent z.1.val)
      (M.nonminimum_subset_original z hv) (M.nonminimum_subset_original z hw) hne
  have hpalette (z : M.NonminimumIndex) (_ : z ∈ Finset.univ) : f z ∈ C :=
    (Finset.mem_sdiff.mp (allowedPalette_mem (hf z)).1).1
  have hsafe (z : M.NonminimumIndex) (_ : z ∈ Finset.univ)
      (v : V) (hv : v ∈ M.nonminimumPart z) (w : V) (hw : w ∈ M.S2)
      (hAdj : G.Adj v w) : f z ≠ M.c2 w := by
    by_cases hwClass : w ∈ D.originalClass z.1.val
    · exact fun _ => G.isIndepSet_iff.mp (D.original_independent z.1.val)
        (M.nonminimum_subset_original z hv) hwClass hAdj.ne hAdj
    · intro heq
      have hnot := (Finset.mem_sdiff.mp (allowedPalette_mem (hf z)).1).2
      exact hnot (Finset.mem_image.mpr ⟨w, Finset.mem_sdiff.mpr ⟨hw, hwClass⟩, heq.symm⟩)
  obtain ⟨hproper, hold⟩ := paintParts_distinct_partial G C M.S2 Finset.univ M.nonminimumPart f M.c2
    M.nonminimum_disjoint (by simpa only [M.nonminimum_cover] using M.P3_disjoint_S2)
    hIndependent (fun _ _ _ _ heq => hfInjective heq) M.extension.proper hpalette hsafe
  refine ⟨{
    assignment := f
    injective := hfInjective
    colour := paintParts Finset.univ M.nonminimumPart f M.c2
    proper := by simpa only [M.nonminimum_cover] using hproper
    old_fixed := hold
    forbidden := ?_
    on_part := fun z v hv => paintParts_on_part Finset.univ M.nonminimumPart f M.c2
      M.nonminimum_disjoint z (Finset.mem_univ _) v hv }⟩
  intro v hv
  rw [← M.nonminimum_cover] at hv
  obtain ⟨z, _, hvz⟩ := Finset.mem_biUnion.mp hv
  rw [paintParts_on_part Finset.univ M.nonminimumPart f M.c2 M.nonminimum_disjoint z
    (Finset.mem_univ _) v hvz]
  exact (allowedPalette_mem (hf z)).2 v hvz

namespace ThirdStage
variable {M : MaximalStage D} (T : ThirdStage M)

abbrev S3 (_T : ThirdStage M) : Finset V := M.S2 ∪ M.P3
abbrev Y (_T : ThirdStage M) (i : Fin m) : Finset V := (D.data i).Y
abbrev y (_T : ThirdStage M) (i : Fin m) : ℕ := (D.data i).y
abbrev L (i : Fin m) : Finset ℕ := allowedPalette
  (C \ (T.S3 \ D.originalClass i).image T.colour) D.template.forbidden (T.Y i)

/-- A fixed original class uses at most t_i newly selected colours. -/
theorem class_colour_bound (i : Fin m) (hi : i ∈ M.remaining) :
    ((D.X i \ T.Y i).image T.colour).card ≤ D.t i := by
  let J := Finset.univ.erase (D.data i).minimum.index
  let f : ↥J → ℕ := fun j => T.assignment ⟨⟨i, hi⟩, j⟩
  have hsub : (D.X i \ T.Y i).image T.colour ⊆ Finset.univ.image f := by
    intro c hc
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hc
    rw [← (D.data i).nonminimum_cover] at hv
    obtain ⟨j, hj, hvj⟩ := Finset.mem_biUnion.mp hv
    exact Finset.mem_image.mpr ⟨⟨j, hj⟩, Finset.mem_univ _, (T.on_part ⟨⟨i, hi⟩, ⟨j, hj⟩⟩ v hvj).symm⟩
  have hcard : (Finset.univ.image f).card ≤ D.t i := by
    calc
      (Finset.univ.image f).card ≤ (Finset.univ : Finset ↥J).card := Finset.card_image_le
      _ = D.t i := by rw [Finset.card_univ, Fintype.card_coe]; exact (D.data i).nonminimum_count
  exact (Finset.card_le_card hsub).trans hcard

/-- Equation(6), with every subtracted allowance recorded additively. -/
theorem third_outside_bound (i : Fin m) (hi : i ∈ M.remaining) :
    (((T.S3 \ D.originalClass i).image T.colour).card) +
      (D.template.precoloured ∩ D.originalClass i).card +
      forbiddenWeight D.template.forbidden (D.uncoloured i) / k + D.tau ≤ 2 * k := by
  have hnew := outside_component_image_card_le (∅ : Finset V) (D.originalClass i)
    M.remaining (fun j => D.X j \ T.Y j) T.colour D.t i
    (Finset.sdiff_subset.trans (D.X_subset_original i))
    (fun j hj => T.class_colour_bound j hj)
  simp only [Finset.empty_union, Finset.empty_sdiff, Finset.card_empty, zero_add] at hnew
  have hOldImage : (M.S2 \ D.originalClass i).image T.colour =
      (M.S2 \ D.originalClass i).image M.c2 :=
    Finset.image_congr (fun v hv => T.old_fixed v (Finset.mem_sdiff.mp hv).1)
  have hsplit : ((T.S3 \ D.originalClass i).image T.colour).card ≤
      ((M.S2 \ D.originalClass i).image M.c2).card +
        ((M.P3 \ D.originalClass i).image T.colour).card := by
    change (((M.S2 ∪ M.P3) \ D.originalClass i).image T.colour).card ≤ _
    rw [Finset.union_sdiff_distrib, Finset.image_union, hOldImage]
    exact Finset.card_union_le _ _
  have hSecond := M.second_outside_bound i
  have hsum := Finset.sum_erase_add M.remaining D.t hi
  have hqt := (D.data i).q_add_t
  change ((M.P3 \ D.originalClass i).image T.colour).card ≤ _ at hnew
  change (∑ j ∈ M.remaining.erase i, D.t j) + D.t i = M.s1 at hsum
  change D.q i + D.t i = forbiddenWeight D.template.forbidden (D.uncoloured i) / k at hqt
  omega

/-- The actual final part palette satisfies the list-size lower bound
used by the ranked representative argument. -/
theorem final_palette_lower (i : Fin m) (hi : i ∈ M.remaining) :
    C.card + D.tau + (D.template.precoloured ∩ D.originalClass i).card +
      forbiddenWeight D.template.forbidden (D.uncoloured i) / k ≤
        2 * k + (T.L i).card + T.y i := by
  have h := T.third_outside_bound i hi
  have hfree : C.card ≤ (C \ (T.S3 \ D.originalClass i).image T.colour).card +
      ((T.S3 \ D.originalClass i).image T.colour).card := Finset.card_le_card_sdiff_add_card
  have hallowed := allowed_card_add_weight_ge (C \ (T.S3 \ D.originalClass i).image T.colour)
    D.template.forbidden (T.Y i)
  change (C \ (T.S3 \ D.originalClass i).image T.colour).card ≤ (T.L i).card + T.y i at hallowed
  omega

end ThirdStage
end
end HadwigerConstant.Nguyen
