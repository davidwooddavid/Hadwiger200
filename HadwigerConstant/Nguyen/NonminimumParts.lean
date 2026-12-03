import HadwigerConstant.Nguyen.MaximalStage
import HadwigerConstant.Nguyen.MinimumParts

/-! # The actual nonminimum parts at Nguyen's third colouring step -/

namespace HadwigerConstant.Nguyen

open Graph Extraction
open scoped BigOperators Classical
noncomputable section

universe u
variable {V : Type u} [DecidableEq V] {G : SimpleGraph V} {C : Finset ℕ}
  {U : Finset V} {k m : ℕ} {D : ChromaticContext G C U k m}

namespace MaximalStage
variable (M : MaximalStage D)

abbrev NonminimumIndex := (i : ↥M.remaining) ×
  ↥(Finset.univ.erase (D.data i.val).minimum.index)
abbrev nonminimumPart (z : M.NonminimumIndex) : Finset V := (D.data z.1.val).part z.2.val
abbrev P3 : Finset V := M.remaining.biUnion (fun i => D.X i \ (D.data i).Y)

theorem nonminimum_index_card : Fintype.card M.NonminimumIndex = M.s1 := by
  rw [Fintype.card_sigma]
  have hterm (i : ↥M.remaining) :
      Fintype.card ↥(Finset.univ.erase (D.data i.val).minimum.index) = D.t i.val := by
    rw [Fintype.card_coe]
    exact (D.data i.val).nonminimum_count
  simp_rw [hterm]
  exact Finset.sum_coe_sort M.remaining D.t

theorem nonminimum_subset_original (z : M.NonminimumIndex) :
    M.nonminimumPart z ⊆ D.originalClass z.1.val :=
  ((D.data z.1.val).part_subset_residual z.2.val).trans (D.X_subset_original z.1.val)

theorem nonminimum_disjoint : Pairwise fun z w : M.NonminimumIndex =>
    Disjoint (M.nonminimumPart z) (M.nonminimumPart w) := by
  rintro ⟨i, j⟩ ⟨l, h⟩ hne
  by_cases hil : i = l
  · subst l
    have hjh : j.val ≠ h.val := by
      intro heq
      have h' : j = h := Subtype.ext heq
      subst h
      exact hne rfl
    exact (D.data i.val).disjoint hjh
  · have hval : i.val ≠ l.val := fun heq => hil (Subtype.ext heq)
    exact (D.original_disjoint hval).mono
      (M.nonminimum_subset_original ⟨i, j⟩) (M.nonminimum_subset_original ⟨l, h⟩)

theorem nonminimum_cover : Finset.univ.biUnion M.nonminimumPart = M.P3 := by
  ext v
  constructor
  · intro hv
    obtain ⟨z, _, hvz⟩ := Finset.mem_biUnion.mp hv
    apply Finset.mem_biUnion.mpr
    refine ⟨z.1.val, z.1.property, ?_⟩
    rw [← (D.data z.1.val).nonminimum_cover]
    exact Finset.mem_biUnion.mpr ⟨z.2.val, z.2.property, hvz⟩
  · intro hv
    obtain ⟨i, hi, hvi⟩ := Finset.mem_biUnion.mp hv
    rw [← (D.data i).nonminimum_cover] at hvi
    obtain ⟨j, hj, hvj⟩ := Finset.mem_biUnion.mp hvi
    exact Finset.mem_biUnion.mpr ⟨⟨⟨i, hi⟩, ⟨j, hj⟩⟩, Finset.mem_univ _, hvj⟩

theorem P3_disjoint_S2 : Disjoint M.S2 M.P3 := by
  apply Finset.disjoint_left.mpr
  intro v hvS hvP
  obtain ⟨i, hi, hvi⟩ := Finset.mem_biUnion.mp hvP
  exact Finset.disjoint_left.mp (M.S2_disjoint_X i hi) hvS (Finset.mem_sdiff.mp hvi).1

/-- Every nonminimum part has an actual palette of at least the total
number of such parts. Only old colours outside its original independent
class are excluded. -/
theorem nonminimum_palette_card (z : M.NonminimumIndex) :
    M.s1 ≤ (allowedPalette (C \ (M.S2 \ D.originalClass z.1.val).image M.c2)
      D.template.forbidden (M.nonminimumPart z)).card := by
  have hfree := M.free_palette_lower z.1.val
  have hallowed := allowed_card_add_weight_ge (C \ (M.S2 \ D.originalClass z.1.val).image M.c2)
    D.template.forbidden (M.nonminimumPart z)
  have hfit := (D.data z.1.val).fit z.2.val
  change forbiddenWeight D.template.forbidden (M.nonminimumPart z) < k at hfit
  omega

end MaximalStage
end
end HadwigerConstant.Nguyen
