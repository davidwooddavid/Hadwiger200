import HadwigerConstant.Nguyen.ChromaticContext
import HadwigerConstant.Nguyen.MaximalResidualWeight

/-! # Nguyen's actual maximal residual stage and Claim4.8 -/

namespace HadwigerConstant.Nguyen

open Graph Extraction
open scoped BigOperators Classical

noncomputable section

universe u
variable {V : Type u} [DecidableEq V] {G : SimpleGraph V} {C : Finset ℕ}
  {U : Finset V} {k m : ℕ}

/-- A maximal actual residual extension with no zero-t index selected. -/
structure MaximalStage (D : ChromaticContext G C U k m) where
  selected : Finset (Fin m)
  positive : ∀ i ∈ selected, 0 < D.t i
  extension : ResidualExtension G C D.template.forbidden D.S1 D.c1 D.X D.t selected
  maximal : ∀ J : Finset (Fin m), (∀ i ∈ J, 0 < D.t i) →
    Nonempty (ResidualExtension G C D.template.forbidden D.S1 D.c1 D.X D.t J) →
    J.card ≤ selected.card

/-- Existence follows by maximising the cardinality of a literal finite
family of feasible partial colourings. -/
theorem exists_maximal_stage (D : ChromaticContext G C U k m) : Nonempty (MaximalStage D) := by
  obtain ⟨S, hpos, hExt, hmax⟩ := exists_maximal_residual_extension G C D.template.forbidden
    D.S1 D.c1 D.X D.t D.reduction.proper
  obtain ⟨E⟩ := hExt
  exact ⟨⟨S, hpos, E, hmax⟩⟩

namespace MaximalStage

variable {D : ChromaticContext G C U k m} (M : MaximalStage D)

abbrev remaining : Finset (Fin m) := Finset.univ \ M.selected
abbrev positiveRemaining : Finset (Fin m) := M.remaining.filter (fun i => 0 < D.t i)
abbrev s1 : ℕ := ∑ i ∈ M.remaining, D.t i
abbrev s2 : ℕ := ∑ i ∈ M.selected, D.t i
abbrev S2 : Finset V := D.S1 ∪ M.selected.biUnion D.X
abbrev c2 : V → ℕ := M.extension.colour

theorem s1_add_s2 : M.s1 + M.s2 = ∑ i : Fin m, D.t i :=
  Finset.sum_sdiff (Finset.subset_univ M.selected)

theorem remaining_iff (i : Fin m) : i ∈ M.remaining ↔ i ∉ M.selected := by simp [remaining]

theorem S2_disjoint_X (i : Fin m) (hi : i ∈ M.remaining) : Disjoint M.S2 (D.X i) := by
  apply Finset.disjoint_union_left.mpr
  refine ⟨D.S1_disjoint_X i, ?_⟩
  apply Finset.disjoint_left.mpr
  intro x hxS hxi
  obtain ⟨j, hj, hxj⟩ := Finset.mem_biUnion.mp hxS
  have hji : j ≠ i := by intro h; subst j; exact (M.remaining_iff i).mp hi hj
  exact Finset.disjoint_left.mp (D.X_disjoint hji) hxj hxi

/-- Equation(5), written additively so no negative natural expression
or unproved subtrahend bound is hidden. -/
theorem second_outside_bound (i : Fin m) :
    (((M.S2 \ D.originalClass i).image M.c2).card) + M.s1 +
      (D.template.precoloured ∩ D.originalClass i).card + D.q i + D.tau ≤ 2 * k := by
  have h := outside_extension_image_card_le D.S1 (M.selected.biUnion D.X) (D.originalClass i)
    D.c1 M.c2 M.extension.base_fixed
  have hfirst := D.first_outside_bound i
  have hnew := M.extension.colour_bound
  have hsplit := M.s1_add_s2
  have hsum := D.sum_t_add_sum_q
  have hbudget := D.exact_budget
  change (((M.S2 \ D.originalClass i).image M.c2).card) ≤ _ at h
  change ((M.selected.biUnion D.X).image M.c2).card ≤ M.s2 at hnew
  omega

/-- The actual available palette outside one original independent class
has exactly the lower bound required by Claim4.8. -/
theorem free_palette_lower (i : Fin m) :
    k + (C.card - 3 * k) + D.tau + M.s1 +
      (D.template.precoloured ∩ D.originalClass i).card + D.q i ≤
        (C \ (M.S2 \ D.originalClass i).image M.c2).card := by
  have h := M.second_outside_bound i
  have hC := D.palette
  have hcard : C.card ≤ (C \ (M.S2 \ D.originalClass i).image M.c2).card +
      ((M.S2 \ D.originalClass i).image M.c2).card := Finset.card_le_card_sdiff_add_card
  omega

/-- Full Claim4.8 with the corrected nonnegative excess. The zero-t
case is immediate, so the selected family never needs padded vertices. -/
theorem residual_weight_lower (i : Fin m) (hi : i ∈ M.remaining) :
    D.t i * ((C.card - 3 * k) + D.tau + M.s1 +
      (D.template.precoloured ∩ D.originalClass i).card + D.q i) ≤ D.x i := by
  by_cases ht : D.t i = 0
  · simp only [ht, zero_mul, Nat.zero_le]
  have hti : 0 < D.t i := by omega
  have hfree := M.free_palette_lower i
  have hfree_k : k ≤ (C \ (M.S2 \ D.originalClass i).image M.c2).card := by omega
  have hcoeff : (C.card - 3 * k) + D.tau + M.s1 +
      (D.template.precoloured ∩ D.originalClass i).card + D.q i ≤
      (C \ (M.S2 \ D.originalClass i).image M.c2).card - k := by omega
  have h := maximal_residual_weight_lower M.extension M.positive M.maximal i
    ((M.remaining_iff i).mp hi) hti (D.originalClass i) k (D.x i) (D.data i).n (D.data i).part
    (D.original_independent i) (D.X_subset_original i) (M.S2_disjoint_X i hi)
    (D.data i).residual_count (D.data i).disjoint (D.data i).cover (D.data i).fit
    (D.data i).residual_weight_le hfree_k
  exact (Nat.mul_le_mul_left (D.t i) hcoeff).trans h

end MaximalStage

end
end HadwigerConstant.Nguyen
