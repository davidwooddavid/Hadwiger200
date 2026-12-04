import Mathlib

/-! Actual decreasing weight order and exact prefix-rank bounds for
Nguyen's final finite-palette assignment, Claim4.11. -/

set_option autoImplicit false
namespace HadwigerConstant.Nguyen
open scoped BigOperators Classical
universe u

/-- Sort the actual finite index type by decreasing x, retaining a
bijection to every original class, including when the family is empty. -/
theorem exists_descending_enumeration {I : Type u} [Fintype I] [DecidableEq I] (x : I → ℕ) :
    ∃ n : ℕ, ∃ e : Fin n ≃ I, Antitone (fun j => x (e j)) := by
  classical
  let r : I → I → Prop := fun a b => x b ≤ x a
  letI : IsTrans I r := ⟨fun _ _ _ hab hbc => hbc.trans hab⟩
  letI : Std.Total r := ⟨fun a b => Nat.le_total (x b) (x a)⟩
  let L := (Finset.univ : Finset I).toList.mergeSort (fun a b => decide (r a b))
  have hperm : L.Perm (Finset.univ : Finset I).toList := List.mergeSort_perm _ _
  have hnodup : L.Nodup := hperm.nodup_iff.mpr (Finset.nodup_toList _)
  have hsurj : Function.Surjective L.get := by
    intro i
    exact List.mem_iff_get.mp (hperm.mem_iff.mpr (by simp))
  let e : Fin L.length ≃ I := Equiv.ofBijective L.get ⟨hnodup.injective_get, hsurj⟩
  have hsorted : L.Pairwise r := List.pairwise_mergeSort' r (Finset.univ : Finset I).toList
  refine ⟨L.length, e, ?_⟩
  intro i j hij
  rcases Fin.eq_or_lt_of_le hij with rfl | hlt
  · exact Nat.le_refl _
  · exact hsorted.rel_get_of_lt hlt

/-- Every one of the first rank entries is at least the rank-th value. -/
theorem descending_rank_sum {I : Type u} [Fintype I] {n : ℕ}
    (x : I → ℕ) (e : Fin n ≃ I) (hdesc : Antitone (fun j => x (e j))) (q : Fin n) :
    (q.val + 1) * x (e q) ≤ ∑ i : I, x i := by
  have hprefix := Finset.sum_le_sum (fun j (hj : j ∈ Finset.Iic q) => hdesc (Finset.mem_Iic.mp hj))
  have hprefix' : (q.val + 1) * x (e q) ≤ ∑ j ∈ Finset.Iic q, x (e j) := by
    simpa only [Finset.sum_const, Fin.card_Iic, smul_eq_mul] using hprefix
  have hsub : (∑ j ∈ Finset.Iic q, x (e j)) ≤ ∑ j : Fin n, x (e j) :=
    Finset.sum_le_sum_of_subset (Finset.subset_univ _)
  exact (hprefix'.trans hsub).trans_eq (Equiv.sum_comp e x)

/-- The literal finite greedy choice, with each rank avoiding all earlier
chosen colours. Only actual elements of the given lists are selected. -/
theorem distinct_representatives_by_rank (n : ℕ) (L : Fin n → Finset ℕ)
    (hcard : ∀ j, j.val + 1 ≤ (L j).card) :
    ∃ f : Fin n → ℕ, Function.Injective f ∧ ∀ j, f j ∈ L j := by
  classical
  induction n with
  | zero => exact ⟨Fin.elim0, by intro i; exact Fin.elim0 i, by intro i; exact Fin.elim0 i⟩
  | succ n ih =>
      obtain ⟨f, hf, hmem⟩ := ih (fun j => L j.castSucc) (fun j => hcard j.castSucc)
      let C : Finset ℕ := Finset.univ.image f
      have hC : C.card = n := by rw [Finset.card_image_of_injective _ hf]; simp
      obtain ⟨c, hc, hcC⟩ := Finset.exists_mem_notMem_of_card_lt_card
        (show C.card < (L (Fin.last n)).card by have h := hcard (Fin.last n); simp only [Fin.val_last] at h; omega)
      have hnot : c ∉ Set.range f := by
        rintro ⟨j, hj⟩
        exact hcC (Finset.mem_image.mpr ⟨j, Finset.mem_univ _, hj⟩)
      refine ⟨Fin.snoc f c, Fin.snoc_injective_of_injective hf hnot, ?_⟩
      intro j
      refine Fin.lastCases ?_ ?_ j
      · simpa only [Fin.snoc_last] using hc
      · intro i
        simpa only [Fin.snoc_castSucc] using hmem i

/-- Transfer the source's ranked greedy choice back to the original labels. -/
theorem distinct_representatives_in_order {I : Type u} {n : ℕ}
    (e : Fin n ≃ I) (L : I → Finset ℕ) (hcard : ∀ j, j.val + 1 ≤ (L (e j)).card) :
    ∃ f : I → ℕ, Function.Injective f ∧ ∀ i, f i ∈ L i := by
  obtain ⟨g, hg, hmem⟩ := distinct_representatives_by_rank n (fun j => L (e j)) hcard
  refine ⟨g ∘ e.symm, hg.comp e.symm.injective, ?_⟩
  intro i
  simpa only [Function.comp_apply, Equiv.apply_symm_apply] using hmem (e.symm i)

end HadwigerConstant.Nguyen
