import HadwigerConstant.Extraction.IntegralPrefixBudgetResult

/-!
# The actual sorted prefix for the improved extraction template

Sort the forbidden-set sizes and apply the complete integral budget7.5.
The output is an actual prefix set of fewer than2k vertices, with the
exact C_sigma bound at every remaining vertex.
-/

set_option autoImplicit false

namespace HadwigerConstant.Extraction

universe u
variable {V : Type u} [DecidableEq V]

theorem exists_reserved_constrained_prefix (S : Finset V) (weight : V → ℕ)
    (σ h ell : ℝ) (k : ℕ) (hσ : 9 ≤ σ) (hh : 0 ≤ h) (hk : 1 ≤ k)
    (hkh : 3 * h / 2 ≤ (k : ℝ)) (hell : 0 ≤ ell)
    (hbound : ∀ x ∈ S, weight x < k)
    (hbudget : (∑ x ∈ S, (weight x : ℝ)) ≤ (k : ℝ) * ell) :
    ∃ P ⊆ S, P.card < 2 * k ∧
      prefixCost σ h P.card ≤ ell + prefixAverage σ h k ∧
      ∀ x ∈ S \ P, (weight x : ℝ) + prefixCost σ h P.card ≤ ell + prefixAverage σ h k := by
  classical
  let r : V → V → Prop := fun x y => weight y ≤ weight x
  letI : Std.Total r := ⟨fun x y => Nat.le_total (weight y) (weight x)⟩
  letI : IsTrans V r := ⟨fun _ _ _ hxy hyz => Nat.le_trans hyz hxy⟩
  letI : Std.Refl r := ⟨fun _ => le_rfl⟩
  let vs := S.toList.mergeSort (fun x y => decide (r x y))
  have hsorted : vs.Pairwise r := List.pairwise_mergeSort' r S.toList
  have hperm : List.Perm vs S.toList := List.mergeSort_perm _ _
  have hnodup : vs.Nodup := hperm.nodup_iff.mpr S.nodup_toList
  have hgetinj : Function.Injective vs.get := List.nodup_iff_injective_get.mp hnodup
  have hmem (x : V) : x ∈ vs ↔ x ∈ S := hperm.mem_iff.trans (by simp)
  let n := vs.length
  have hgetmem (i : Fin n) : vs.get i ∈ S := (hmem _).mp (List.get_mem vs i)
  have himage : Finset.univ.image vs.get = S := by
    ext x
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    exact (List.mem_iff_get (l := vs) (a := x)).symm.trans (hmem x)
  have hsumGet : (∑ i : Fin n, (weight (vs.get i) : ℝ)) = ∑ x ∈ S, (weight x : ℝ) := by
    calc
      _ = ∑ x ∈ Finset.univ.image vs.get, (weight x : ℝ) :=
        (Finset.sum_image (fun _ _ _ _ heq => hgetinj heq)).symm
      _ = _ := by rw [himage]
  let b (i : ℕ) := if hi : i < n then weight (vs.get ⟨i, hi⟩) else 0
  have hb (i : ℕ) : b i < k := by
    by_cases hi : i < n
    · simpa only [b, dif_pos hi] using hbound _ (hgetmem ⟨i, hi⟩)
    · simp only [b, dif_neg hi]
      omega
  have hbzero (i : ℕ) (hi : n ≤ i) : b i = 0 := by simp [b, Nat.not_lt.mpr hi]
  have hbsum : (∑ i ∈ Finset.range n, (b i : ℝ)) ≤ (k : ℝ) * ell := by
    rw [← Fin.sum_univ_eq_sum_range (fun i => (b i : ℝ)) n]
    have heq : (∑ i : Fin n, (b i.val : ℝ)) = ∑ i : Fin n, (weight (vs.get i) : ℝ) := by
      apply Finset.sum_congr rfl
      intro i _
      simp only [b, dif_pos i.isLt]
      apply congrArg (fun x => (weight x : ℝ))
      apply congrArg vs.get
      exact Fin.ext rfl
    rw [heq, hsumGet]
    exact hbudget
  obtain ⟨j, hjn, hjbound, hjb⟩ := prefix_budget hσ hh hk hkh hell b hbzero
    (fun i _ => hb i) hbsum
  let P := Finset.univ.image (fun i : Fin j => vs.get (Fin.castLE hjn i))
  have hcastinj : Function.Injective (fun i : Fin j => Fin.castLE hjn i) := by
    intro a c heq
    exact Fin.ext (congrArg (fun z : Fin n => z.val) heq)
  have hPcard : P.card = j := by
    have hfun : Function.Injective (fun i : Fin j => vs.get (Fin.castLE hjn i)) :=
      fun _ _ heq => hcastinj (hgetinj heq)
    change (Finset.univ.image (fun i : Fin j => vs.get (Fin.castLE hjn i))).card = j
    rw [Finset.card_image_of_injective _ hfun]
    simp
  have hPS : P ⊆ S := by
    intro x hx
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
    exact hgetmem _
  refine ⟨P, hPS, by simpa only [hPcard] using hjbound, ?_, ?_⟩
  · rw [hPcard]
    exact (le_add_of_nonneg_left (Nat.cast_nonneg (b j))).trans hjb
  intro x hx
  obtain ⟨hxS, hxP⟩ := Finset.mem_sdiff.mp hx
  obtain ⟨i, hix⟩ := List.mem_iff_get.mp ((hmem x).mpr hxS)
  have hji : j ≤ i.val := by
    by_contra h
    have hij : i.val < j := by omega
    apply hxP
    apply Finset.mem_image.mpr
    refine ⟨⟨i.val, hij⟩, Finset.mem_univ _, ?_⟩
    have hcast : Fin.castLE hjn ⟨i.val, hij⟩ = i := Fin.ext rfl
    simpa only [hcast] using hix
  have hjlt : j < n := lt_of_le_of_lt hji i.isLt
  have hrel := hsorted.rel_get_of_le (show (⟨j, hjlt⟩ : Fin n) ≤ i from hji)
  change weight (vs.get i) ≤ weight (vs.get ⟨j, hjlt⟩) at hrel
  rw [hix] at hrel
  have hbj : b j = weight (vs.get ⟨j, hjlt⟩) := dif_pos hjlt
  rw [hPcard]
  rw [hbj] at hjb
  have hrel' : (weight x : ℝ) ≤ weight (vs.get ⟨j, hjlt⟩) := by exact_mod_cast hrel
  linarith

assert_no_sorry exists_reserved_constrained_prefix
#print axioms exists_reserved_constrained_prefix

end HadwigerConstant.Extraction
