import HadwigerConstant.Knitting.PartialForests

/-!
# Merging actual partial-forest components

Both exchanges in Section4 replace selected components of one owner by
a minimal terminal tree inside a connected candidate. This file retains
all untouched component trees and proves the exact component-count and
vertex-order identities used by the two minimisation criteria.
-/

set_option autoImplicit false

namespace HadwigerConstant.Knitting.PartialForest

open scoped Classical

universe u v
variable {V : Type u} {I : Type v} {G : SimpleGraph V} {groups : I → Finset V}

noncomputable def mergedPiece (j : I) (A : Finset (ForestPiece G groups))
    (howner : ∀ B ∈ A, B.owner = j)
    (T : TerminalTree G (A.biUnion (fun B => B.roots))) : ForestPiece G groups where
  owner := j
  roots := A.biUnion (fun B => B.roots)
  roots_sub := by
    intro r hr
    obtain ⟨B, hB, hrB⟩ := Finset.mem_biUnion.mp hr
    simpa [howner B hB] using B.roots_sub hrB
  tree := T

theorem mergedPiece_not_mem (F : PartialForest G groups) (j : I)
    (A : Finset (ForestPiece G groups)) (howner : ∀ B ∈ A, B.owner = j)
    (T : TerminalTree G (A.biUnion (fun B => B.roots)))
    (havoid : ∀ B ∈ F.components \ A, Disjoint T.vertices B.tree.vertices) :
    mergedPiece j A howner T ∉ F.components \ A := by
  intro hmem
  have hd := havoid _ hmem
  obtain ⟨r, hr⟩ := T.terminal_nonempty
  exact Finset.disjoint_left.mp hd (T.contains hr) (T.contains hr)

noncomputable def merge (F : PartialForest G groups) (j : I)
    (A : Finset (ForestPiece G groups)) (howner : ∀ B ∈ A, B.owner = j)
    (T : TerminalTree G (A.biUnion (fun B => B.roots)))
    (havoid : ∀ B ∈ F.components \ A, Disjoint T.vertices B.tree.vertices) : PartialForest G groups where
  components := insert (mergedPiece j A howner T) (F.components \ A)
  disjoint := by
    intro B hB D hD hne
    rcases Finset.mem_insert.mp hB with rfl | hB
    · rcases Finset.mem_insert.mp hD with rfl | hD
      · exact (hne rfl).elim
      · exact havoid D hD
    · rcases Finset.mem_insert.mp hD with rfl | hD
      · exact (havoid B hB).symm
      · exact F.disjoint B (Finset.mem_sdiff.mp hB).1 D (Finset.mem_sdiff.mp hD).1 hne
  covers := by
    intro i r hr
    obtain ⟨B, hB, hBi, hrB⟩ := F.covers i r hr
    by_cases hBA : B ∈ A
    · refine ⟨mergedPiece j A howner T, Finset.mem_insert_self _ _, ?_, ?_⟩
      · exact (howner B hBA).symm.trans hBi
      · exact Finset.mem_biUnion.mpr ⟨B, hBA, hrB⟩
    · exact ⟨B, Finset.mem_insert_of_mem (Finset.mem_sdiff.mpr ⟨hB, hBA⟩), hBi, hrB⟩

theorem order_eq_sum (F : PartialForest G groups) :
    F.order = ∑ B ∈ F.components, B.tree.vertices.card := by
  exact Finset.card_biUnion (fun B hB D hD hne => F.disjoint B hB D hD hne)

theorem merge_component_count (F : PartialForest G groups) (j : I)
    (A : Finset (ForestPiece G groups)) (hA : A ⊆ F.components)
    (howner : ∀ B ∈ A, B.owner = j)
    (T : TerminalTree G (A.biUnion (fun B => B.roots)))
    (havoid : ∀ B ∈ F.components \ A, Disjoint T.vertices B.tree.vertices) :
    (F.merge j A howner T havoid).components.card + A.card = F.components.card + 1 := by
  have hnot := mergedPiece_not_mem F j A howner T havoid
  rw [merge, Finset.card_insert_of_notMem hnot]
  have h := Finset.card_sdiff_add_card_eq_card hA
  omega

theorem merge_order (F : PartialForest G groups) (j : I)
    (A : Finset (ForestPiece G groups)) (hA : A ⊆ F.components)
    (howner : ∀ B ∈ A, B.owner = j)
    (T : TerminalTree G (A.biUnion (fun B => B.roots)))
    (havoid : ∀ B ∈ F.components \ A, Disjoint T.vertices B.tree.vertices) :
    (F.merge j A howner T havoid).order + (A.biUnion (fun B => B.tree.vertices)).card =
      F.order + T.vertices.card := by
  have hnot := mergedPiece_not_mem F j A howner T havoid
  rw [order_eq_sum, order_eq_sum, merge, Finset.sum_insert hnot]
  have hactive : (A.biUnion (fun B => B.tree.vertices)).card = ∑ B ∈ A, B.tree.vertices.card :=
    Finset.card_biUnion (fun B hB D hD hne => F.disjoint B (hA hB) D (hA hD) hne)
  rw [hactive]
  have hsum := Finset.sum_sdiff hA (f := fun B => B.tree.vertices.card)
  change T.vertices.card + (∑ B ∈ F.components \ A, B.tree.vertices.card) +
    (∑ B ∈ A, B.tree.vertices.card) = (∑ B ∈ F.components, B.tree.vertices.card) + T.vertices.card
  omega

/-- One active component cannot be replaced by fewer vertices. -/
theorem IsMinimum.merge_order_obstruction (F : PartialForest G groups) {bound : ℕ}
    (hF : F.IsMinimum bound) (j : I)
    (A : Finset (ForestPiece G groups)) (hA : A ⊆ F.components)
    (howner : ∀ B ∈ A, B.owner = j)
    (T : TerminalTree G (A.biUnion (fun B => B.roots)))
    (havoid : ∀ B ∈ F.components \ A, Disjoint T.vertices B.tree.vertices)
    (hpos : 1 ≤ A.card) : (A.biUnion (fun B => B.tree.vertices)).card ≤ T.vertices.card := by
  by_contra h
  let F' := F.merge j A howner T havoid
  have hord := F.merge_order j A hA howner T havoid
  have hcomp := F.merge_component_count j A hA howner T havoid
  have hsmall : F'.order < F.order := by change (F.merge j A howner T havoid).order < F.order; omega
  obtain ⟨hc, ho⟩ := hF.2 F' (hsmall.le.trans hF.1)
  have heq : F.components.card = F'.components.card := by
    change F.components.card ≤ (F.merge j A howner T havoid).components.card at hc
    change F.components.card = (F.merge j A howner T havoid).components.card
    omega
  exact (not_lt_of_ge (ho heq)) hsmall

/-- Merging two or more components must increase the order of the minimum. -/
theorem IsMinimum.merge_component_obstruction (F : PartialForest G groups) {bound : ℕ}
    (hF : F.IsMinimum bound) (j : I)
    (A : Finset (ForestPiece G groups)) (hA : A ⊆ F.components)
    (howner : ∀ B ∈ A, B.owner = j)
    (T : TerminalTree G (A.biUnion (fun B => B.roots)))
    (havoid : ∀ B ∈ F.components \ A, Disjoint T.vertices B.tree.vertices)
    (hpos : 2 ≤ A.card) : (A.biUnion (fun B => B.tree.vertices)).card < T.vertices.card := by
  by_contra h
  let F' := F.merge j A howner T havoid
  have hord := F.merge_order j A hA howner T havoid
  have hcomp := F.merge_component_count j A hA howner T havoid
  have hsmall : F'.order ≤ F.order := by change (F.merge j A howner T havoid).order ≤ F.order; omega
  have hc := (hF.2 F' (hsmall.trans hF.1)).1
  change F.components.card ≤ (F.merge j A howner T havoid).components.card at hc
  omega

/-- A merge of two components cannot fit anywhere within the allowed order bound. -/
theorem IsMinimum.merge_bound_obstruction (F : PartialForest G groups) {bound : ℕ}
    (hF : F.IsMinimum bound) (j : I)
    (A : Finset (ForestPiece G groups)) (hA : A ⊆ F.components)
    (howner : ∀ B ∈ A, B.owner = j)
    (T : TerminalTree G (A.biUnion (fun B => B.roots)))
    (havoid : ∀ B ∈ F.components \ A, Disjoint T.vertices B.tree.vertices)
    (hpos : 2 ≤ A.card) : bound + (A.biUnion (fun B => B.tree.vertices)).card <
      F.order + T.vertices.card := by
  by_contra h
  let F' := F.merge j A howner T havoid
  have hord := F.merge_order j A hA howner T havoid
  have hcomp := F.merge_component_count j A hA howner T havoid
  have hsmall : F'.order ≤ bound := by change (F.merge j A howner T havoid).order ≤ bound; omega
  have hc := (hF.2 F' hsmall).1
  change F.components.card ≤ (F.merge j A howner T havoid).components.card at hc
  omega

assert_no_sorry merge_order
assert_no_sorry IsMinimum.merge_order_obstruction
assert_no_sorry IsMinimum.merge_component_obstruction
assert_no_sorry IsMinimum.merge_bound_obstruction
#print axioms IsMinimum.merge_component_obstruction

end HadwigerConstant.Knitting.PartialForest
