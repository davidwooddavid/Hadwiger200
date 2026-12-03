import HadwigerConstant.Nguyen.TemplateReduction
import HadwigerConstant.Nguyen.ResidualWeights
import HadwigerConstant.Nguyen.OutsideColourImages

/-! # The actual graph and template data after Nguyen's reduction -/

namespace HadwigerConstant.Nguyen

open Graph Extraction
open scoped BigOperators Classical

noncomputable section

universe u
variable {V : Type u} [DecidableEq V] {G : SimpleGraph V} {C : Finset ℕ}
  {U : Finset V} {k m : ℕ}

/-- Actual post-reduction data, retaining one original proper colouring
of the induced graph. The palette threshold is stronger than the
reduction alone needs and is implied by the final49/16 threshold. -/
structure ChromaticContext (G : SimpleGraph V) (C : Finset ℕ) (U : Finset V) (k m : ℕ) where
  positive : 1 ≤ k
  palette : 3 * k ≤ C.card
  template : Template G C U
  witness : template.Witness k
  good : template.Good k
  original : (G.induce (U : Set V)).Coloring (Fin m)
  reduction : FamilyReduction G C template.forbidden
    (uncolouredClass U template.precoloured original) template.precoloured template.colour k

namespace ChromaticContext

variable (D : ChromaticContext G C U k m)

abbrev originalClass (i : Fin m) : Finset V := colourClass U D.original i
abbrev uncoloured (i : Fin m) : Finset V := uncolouredClass U D.template.precoloured D.original i
abbrev data (i : Fin m) := D.reduction.data i
abbrev q (i : Fin m) : ℕ := (D.data i).q
abbrev t (i : Fin m) : ℕ := (D.data i).t
abbrev X (i : Fin m) : Finset V := (D.data i).residual
abbrev x (i : Fin m) : ℕ := (D.data i).x
abbrev p : ℕ := ∑ i : Fin m, forbiddenWeight D.template.forbidden (D.uncoloured i) / k
abbrev tau : ℕ := 2 * k - D.template.precoloured.card - D.p
abbrev S1 : Finset V := D.template.precoloured ∪
  Finset.univ.biUnion (fun i => (D.data i).removed)
abbrev c1 : V → ℕ := D.reduction.colour

theorem original_disjoint : Pairwise fun i j => Disjoint (D.originalClass i) (D.originalClass j) :=
  colourClass_disjoint U D.original

theorem original_independent (i : Fin m) : G.IsIndepSet ((D.originalClass i : Finset V) : Set V) :=
  colourClass_independent U D.original i

theorem uncoloured_subset_original (i : Fin m) : D.uncoloured i ⊆ D.originalClass i :=
  Finset.sdiff_subset

theorem X_subset_original (i : Fin m) : D.X i ⊆ D.originalClass i :=
  Finset.sdiff_subset.trans (D.uncoloured_subset_original i)

theorem X_disjoint : Pairwise fun i j => Disjoint (D.X i) (D.X j) := by
  intro i j hij
  exact (D.original_disjoint hij).mono (D.X_subset_original i) (D.X_subset_original j)

theorem S1_disjoint_X (i : Fin m) : Disjoint D.S1 (D.X i) := by
  apply Finset.disjoint_union_left.mpr
  constructor
  · apply Finset.disjoint_left.mpr
    intro x hxS hxX
    exact (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hxX).1).2 hxS
  · apply Finset.disjoint_left.mpr
    intro x hxRemoved hxX
    obtain ⟨j, _, hxj⟩ := Finset.mem_biUnion.mp hxRemoved
    by_cases hji : j = i
    · subst j
      exact (Finset.mem_sdiff.mp hxX).2 hxj
    · exact Finset.disjoint_left.mp (D.original_disjoint hji)
        (D.uncoloured_subset_original j ((D.data j).removed_subset hxj))
        (D.X_subset_original i hxX)

theorem floor_budget : D.template.precoloured.card + D.p ≤ 2 * k - 1 :=
  precoloured_add_floor_weights_le D.template k D.positive D.witness D.uncoloured
    (uncolouredClass_disjoint U D.template.precoloured D.original)
    (uncolouredClass_cover U D.template.precoloured D.original)

theorem tau_positive : 1 ≤ D.tau := by
  have h := D.floor_budget
  have hk := D.positive
  change 1 ≤ 2 * k - D.template.precoloured.card - D.p
  omega

theorem exact_budget : D.template.precoloured.card + D.p + D.tau = 2 * k := by
  have h := D.floor_budget
  change D.template.precoloured.card + D.p + (2 * k - D.template.precoloured.card - D.p) = 2 * k
  omega

theorem sum_t_add_sum_q : (∑ i : Fin m, D.t i) + (∑ i : Fin m, D.q i) = D.p := by
  have h : (∑ i : Fin m, (D.q i + D.t i)) = D.p := by
    apply Finset.sum_congr rfl
    intro i _
    exact (D.data i).q_add_t
  rw [Finset.sum_add_distrib] at h
  omega

theorem x_lt (i : Fin m) : D.x i < k := (D.data i).x_lt D.positive

theorem sum_x_lt : (∑ i : Fin m, D.x i) < k * D.tau := by
  have hweight := sum_forbiddenWeight_eq D.template D.uncoloured
    (uncolouredClass_disjoint U D.template.precoloured D.original)
    (uncolouredClass_cover U D.template.precoloured D.original)
  have hsum := Finset.sum_le_sum (fun (i : Fin m) (_ : i ∈ Finset.univ) =>
    (D.data i).floor_excess_le)
  rw [Finset.sum_add_distrib, ← Finset.sum_mul] at hsum
  change D.p * k + (∑ i : Fin m, D.x i) ≤ _ at hsum
  rw [hweight] at hsum
  have hcost := D.witness.1
  rw [Template.cost, Extraction.cost_eq k U D.template.precoloured
    D.template.precoloured_subset] at hcost
  have hbudget := D.exact_budget
  nlinarith

/-- The first actual old-colour bound outside one original class. This
retains its precoloured intersection and its own removed-class allowance. -/
theorem first_outside_bound (i : Fin m) :
    (((D.S1 \ D.originalClass i).image D.c1).card) +
      (D.template.precoloured ∩ D.originalClass i).card + D.q i ≤
        D.template.precoloured.card + ∑ j : Fin m, D.q j := by
  have h := outside_component_image_card_le D.template.precoloured (D.originalClass i)
    Finset.univ (fun j => (D.data j).removed) D.c1 D.q i
    ((D.data i).removed_subset.trans (D.uncoloured_subset_original i))
    (fun j _ => D.reduction.colour_bound j)
  have hinter := Finset.card_sdiff_add_card_inter D.template.precoloured (D.originalClass i)
  have hsum := Finset.sum_erase_add Finset.univ D.q (Finset.mem_univ i)
  change (((D.S1 \ D.originalClass i).image D.c1).card) ≤ _ at h
  omega

end ChromaticContext

end
end HadwigerConstant.Nguyen
