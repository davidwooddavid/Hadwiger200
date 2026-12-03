import HadwigerConstant.Nguyen.RankedPaletteBudgets
import HadwigerConstant.Nguyen.RankedPaletteJoin
import HadwigerConstant.Nguyen.RankedBoundsEasy
import HadwigerConstant.Nguyen.PaletteRepresentatives

/-!
# Actual palette representatives in Nguyen's easy branch

First colour the positive-t classes with distinct actual available colours.
Delete exactly those chosen colours from the zero-t lists, put the zero
classes in decreasing x order, and choose their representatives greedily.
The exact global budget and checked pointwise inequality supply every rank.
-/

set_option autoImplicit false
namespace HadwigerConstant.Nguyen
open scoped BigOperators Classical
universe u

theorem easy_ranked_representatives {I : Type u} [Fintype I] [DecidableEq I]
    (k d tau : ℕ) (t x y : I → ℕ) (L : I → Finset ℕ)
    (hk : 1 ≤ k) (hkd : k ≤ 16 * d)
    (hs1 : 1 ≤ ∑ i : I, t i) (htau : d + (∑ i : I, t i) ≤ tau)
    (htaux : ∀ i, tau ≤ x i) (hxk : ∀ i, x i < k)
    (hbudget : (∑ i : I, x i) < k * tau)
    (hmin : ∀ i, (t i + 1) * y i ≤ t i * k + x i)
    (hzero : ∀ i, t i = 0 → y i = x i)
    (hlower : ∀ i, t i * (tau + d + ((∑ j : I, t j) - 1)) ≤ x i)
    (hlist : ∀ i, d + k + tau ≤ (L i).card + y i + 1)
    (heasy : k * ((∑ i : I, t i) - 1) ≤ k * d +
      ((∑ i : I, t i) - 1) * (tau + d + ((∑ i : I, t i) - 1))) :
    ∃ f : I → ℕ, Function.Injective f ∧ ∀ i, f i ∈ L i := by
  classical
  let s1 := ∑ i : I, t i
  let Pos := {i : I // t i ≠ 0}
  let Zero := {i : I // t i = 0}
  have hPosCard : Fintype.card Pos ≤ s1 := positive_class_card_le_sum t
  have hPosL (i : Pos) : Fintype.card Pos ≤ (L i.val).card := by
    have hyk := residual_minimum_lt (hxk i.val) (hmin i.val)
    have hL := hlist i.val
    omega
  obtain ⟨fp, hfp, hfpm⟩ := distinct_representatives_of_card (fun i : Pos => L i.val) hPosL
  let C : Finset ℕ := Finset.univ.image fp
  have hC : C.card ≤ s1 := (Finset.card_image_le).trans (by simpa only [Finset.card_univ] using hPosCard)
  have hshift : (∑ i : Zero, x i.val) + s1 * (tau + d + (s1 - 1)) < k * tau :=
    zero_class_shifted_budget t x (tau + d + (s1 - 1)) (k * tau) hlower hbudget
  obtain ⟨n, e, hdesc⟩ := exists_descending_enumeration (fun i : Zero => x i.val)
  have hZeroL (j : Fin n) : j.val + 1 ≤ (L (e j).val \ C).card := by
    have hsum := descending_rank_sum (fun i : Zero => x i.val) e hdesc j
    have hrank : (j.val + 1) * x (e j).val + s1 * (tau + d + (s1 - 1)) < k * tau := by omega
    have hnum := easy_zero_rank_bound hk hkd hs1 htau (htaux (e j).val) (hxk (e j).val)
      (show 1 ≤ j.val + 1 by omega) hrank heasy
    have hL := hlist (e j).val
    rw [hzero (e j).val (e j).property] at hL
    have hdiff := Finset.card_le_card_sdiff_add_card (s := L (e j).val) (t := C)
    omega
  obtain ⟨fz, hfz, hfzm⟩ := distinct_representatives_in_order e (fun i : Zero => L i.val \ C) hZeroL
  apply join_partition_representatives (fun i => t i = 0) L fz hfz
    (fun i => (Finset.mem_sdiff.mp (hfzm i)).1) fp hfp hfpm
  intro i j heq
  have hnot := (Finset.mem_sdiff.mp (hfzm i)).2
  exact hnot (heq.symm ▸ Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩)

end HadwigerConstant.Nguyen
