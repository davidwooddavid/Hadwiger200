import HadwigerConstant.Nguyen.Templates
import HadwigerConstant.Nguyen.ForbiddenPalette

/-!
# The whole-template colour budget before the reduction

Nguyen's equation(2) bounds the sum of the floor weights and the old
precolours by2k−1. This supplies an actual free palette of at least k
colours at every stage of Lemma4.5.
-/

namespace HadwigerConstant.Nguyen

open Graph Extraction
open scoped BigOperators Classical

noncomputable section

universe u v

variable {V : Type u} [DecidableEq V] {I : Type v} [Fintype I] [DecidableEq I]

omit [DecidableEq I] in
/-- A disjoint partition of the uncoloured domain preserves its exact
forbidden-set weight, rather than merely bounding the union weight. -/
theorem sum_forbiddenWeight_eq {G : SimpleGraph V} {C : Finset ℕ} {U : Finset V}
    (T : Template G C U) (P : I → Finset V)
    (hP : Pairwise fun i j => Disjoint (P i) (P j))
    (hcover : Finset.univ.biUnion P = U \ T.precoloured) :
    (∑ i : I, forbiddenWeight T.forbidden (P i)) =
      ∑ x ∈ U \ T.precoloured, (T.forbidden x).card := by
  rw [← hcover]
  exact (Finset.sum_biUnion (fun i _ j _ hij => hP hij)).symm

omit [DecidableEq I] in
/-- Nguyen equation(2), retaining the integer one that makes the free
palette threshold exactly3k−1. -/
theorem precoloured_add_floor_weights_le {G : SimpleGraph V} {C : Finset ℕ} {U : Finset V}
    (T : Template G C U) (k : ℕ) (hk : 1 ≤ k) (hT : T.Witness k)
    (P : I → Finset V) (hP : Pairwise fun i j => Disjoint (P i) (P j))
    (hcover : Finset.univ.biUnion P = U \ T.precoloured) :
    T.precoloured.card + (∑ i : I, forbiddenWeight T.forbidden (P i) / k) ≤ 2 * k - 1 := by
  have hfloor := Finset.sum_le_sum (fun (i : I) (_ : i ∈ Finset.univ) =>
    Nat.div_mul_le_self (forbiddenWeight T.forbidden (P i)) k)
  rw [← Finset.sum_mul] at hfloor
  rw [sum_forbiddenWeight_eq T P hP hcover] at hfloor
  have hbudget := hT.1
  rw [Template.cost, Extraction.cost_eq k U T.precoloured T.precoloured_subset] at hbudget
  have hscaled : k * (T.precoloured.card + ∑ i : I, forbiddenWeight T.forbidden (P i) / k) < k * (2 * k) := by
    nlinarith
  have hsmall := (Nat.mul_lt_mul_left (show 0 < k by omega)).mp hscaled
  omega

omit [Fintype I] [DecidableEq I] in
/-- Actual colour images of previously processed pieces obey the sum of
their proved palette bounds, with all colour coincidences handled correctly. -/
theorem image_union_parts_card_le (A : Finset V) (S : Finset I) (P : I → Finset V)
    (g : V → ℕ) (q : I → ℕ) (hq : ∀ i ∈ S, ((P i).image g).card ≤ q i) :
    ((A ∪ S.biUnion P).image g).card ≤ A.card + ∑ i ∈ S, q i := by
  rw [Finset.image_union, Finset.biUnion_image]
  have hA : (A.image g).card ≤ A.card := Finset.card_image_le
  have hU := Finset.card_union_le (A.image g) (S.biUnion fun i => (P i).image g)
  have hB : (S.biUnion fun i => (P i).image g).card ≤ ∑ i ∈ S, ((P i).image g).card :=
    Finset.card_biUnion_le
  have hsum := Finset.sum_le_sum (fun i hi => hq i hi)
  omega

omit [DecidableEq V] in
/-- At most2k−1 previously used colours leave at least k actual free colours
under the exact palette threshold3k−1. -/
theorem free_palette_card_ge (C : Finset ℕ) (A : Finset V) (g : V → ℕ) (k : ℕ)
    (hk : 1 ≤ k) (hC : 3 * k - 1 ≤ C.card) (himage : (A.image g).card ≤ 2 * k - 1) :
    k ≤ (C \ A.image g).card := by
  have hbase : C.card ≤ (C \ A.image g).card + (A.image g).card := Finset.card_le_card_sdiff_add_card
  omega

end

end HadwigerConstant.Nguyen
