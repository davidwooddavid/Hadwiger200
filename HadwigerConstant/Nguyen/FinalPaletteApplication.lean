import HadwigerConstant.Nguyen.SaturatedPalette
import HadwigerConstant.Nguyen.RankedPalette
import HadwigerConstant.Nguyen.ExtendRepresentatives

/-! # Applying Claim4.11 to the actual final residual-part palettes -/

namespace HadwigerConstant.Nguyen

open Graph Extraction
open scoped BigOperators Classical
noncomputable section
universe u
variable {V : Type u} [DecidableEq V] {G : SimpleGraph V} {C : Finset ℕ}
  {U : Finset V} {k m : ℕ} {D : ChromaticContext G C U k m} {M : MaximalStage D}

namespace ThirdStage
variable (T : ThirdStage M)

theorem positive_excess_ge_tau (_T : ThirdStage M) (i : Fin m) (hi : i ∈ M.remaining) (ht : 0 < D.t i) :
    D.tau ≤ D.x i := by
  have h := M.residual_weight_lower i hi
  have ht1 : 1 ≤ D.t i := ht
  have hscale := Nat.mul_le_mul_right ((C.card - 3 * k) + D.tau + M.s1 +
    (D.template.precoloured ∩ D.originalClass i).card + D.q i) ht1
  simp only [one_mul] at hscale
  have hbase := hscale.trans h
  omega

/-- Actual distinct available colours for all final minimum parts.
The two finite subset extensions preserve the colours selected by the
ranked construction and exclude their actual used-colour images. -/
theorem final_part_representatives (hm : m ≤ C.card - 2 * k + 2)
    (hkd : k ≤ 16 * (C.card - 3 * k + 1)) :
    ∃ f : ↥M.remaining → ℕ, Function.Injective f ∧ ∀ i, f i ∈ T.L i.val := by
  obtain ⟨J, hJsub, hJpositive, hJcard, houtside⟩ := T.exists_smaller_palette_core hm
  let K := J.filter (fun i => D.tau ≤ D.x i)
  have hKJ : K ⊆ J := Finset.filter_subset _ _
  have hKI : K ⊆ M.remaining := hKJ.trans hJsub
  have hPositiveK (i : Fin m) (hi : i ∈ M.remaining) (ht : 0 < D.t i) : i ∈ K :=
    Finset.mem_filter.mpr ⟨hJpositive i hi ht, T.positive_excess_ge_tau i hi ht⟩
  have hzeroOutside (i : Fin m) (hi : i ∈ M.remaining) (hnot : i ∉ K) : D.t i = 0 := by
    by_contra hn
    exact hnot (hPositiveK i hi (by omega))
  have hsumT : (∑ i : ↥K, D.t i.val) = M.s1 := by
    rw [Finset.sum_coe_sort K D.t]
    exact Finset.sum_subset hKI (fun i hi hnot => hzeroOutside i hi hnot)
  have hbudget : (∑ i : ↥K, D.x i.val) < k * D.tau := by
    rw [Finset.sum_coe_sort K D.x]
    exact (Finset.sum_le_sum_of_subset (Finset.subset_univ K)).trans_lt D.sum_x_lt
  have hlower (i : ↥K) : D.t i.val * (D.tau + (C.card - 3 * k + 1) +
      ((∑ j : ↥K, D.t j.val) - 1)) ≤ D.x i.val := by
    rw [hsumT]
    by_cases ht : D.t i.val = 0
    · simp only [ht, zero_mul, Nat.zero_le]
    · have ht1 : 1 ≤ D.t i.val := by omega
      have hsum : D.t i.val ≤ M.s1 :=
        Finset.single_le_sum (fun j _ => Nat.zero_le (D.t j)) (hKI i.property)
      have hs1 : 1 ≤ M.s1 := ht1.trans hsum
      have hres := M.residual_weight_lower i.val (hKI i.property)
      have heq : D.tau + (C.card - 3 * k + 1) + (M.s1 - 1) =
          (C.card - 3 * k) + D.tau + M.s1 := by omega
      rw [heq]
      exact (Nat.mul_le_mul_left (D.t i.val) (show (C.card - 3 * k) + D.tau + M.s1 ≤
        (C.card - 3 * k) + D.tau + M.s1 +
          (D.template.precoloured ∩ D.originalClass i.val).card + D.q i.val by omega)).trans hres
  have hlist (i : ↥K) : (C.card - 3 * k + 1) + k + D.tau ≤
      (T.L i.val).card + (D.data i.val).y + 1 := by
    have h := T.final_palette_lower i.val (hKI i.property)
    have hC := D.palette
    have hCeq : C.card - 3 * k + 3 * k = C.card := Nat.sub_add_cancel hC
    change C.card + D.tau + (D.template.precoloured ∩ D.originalClass i.val).card +
      forbiddenWeight D.template.forbidden (D.uncoloured i.val) / k ≤
        2 * k + (T.L i.val).card + (D.data i.val).y at h
    have hcore : C.card + D.tau ≤ 2 * k + (T.L i.val).card + (D.data i.val).y :=
      ((Nat.le_add_right (C.card + D.tau) (D.template.precoloured ∩ D.originalClass i.val).card).trans
        (Nat.le_add_right _ (forbiddenWeight D.template.forbidden (D.uncoloured i.val) / k))).trans h
    omega
  obtain ⟨fK, hfK, hfKL⟩ := exists_ranked_palette_representatives k (C.card - 3 * k + 1) D.tau
    (fun i : ↥K => D.t i.val) (fun i => D.x i.val) (fun i => (D.data i.val).y)
    (fun i => T.L i.val) D.positive D.tau_positive hkd
    (fun i => (Finset.mem_filter.mp i.property).2) (fun i => D.x_lt i.val) hbudget
    (fun i => (D.data i.val).minimum_weight_bound)
    (fun i ht => (D.data i.val).y_eq_x_of_t_zero ht) hlower hlist
  have hJnew (i : Fin m) (hi : i ∈ J) (hnot : i ∉ K) : J.card ≤ (T.L i).card := by
    have hxi : D.x i < D.tau := by
      by_contra hn
      exact hnot (Finset.mem_filter.mpr ⟨hi, Nat.le_of_not_gt hn⟩)
    have hti := hzeroOutside i (hJsub hi) hnot
    have hy := (D.data i).y_eq_x_of_t_zero hti
    change T.y i = D.x i at hy
    have h := T.final_palette_lower i (hJsub hi)
    change C.card + D.tau + (D.template.precoloured ∩ D.originalClass i).card +
      forbiddenWeight D.template.forbidden (D.uncoloured i) / k ≤
        2 * k + (T.L i).card + T.y i at h
    rw [hy] at h
    have hC := D.palette
    have hcore : C.card + D.tau ≤ 2 * k + (T.L i).card + D.x i :=
      ((Nat.le_add_right (C.card + D.tau) (D.template.precoloured ∩ D.originalClass i).card).trans
        (Nat.le_add_right _ (forbiddenWeight D.template.forbidden (D.uncoloured i) / k))).trans h
    omega
  obtain ⟨fJ, hfJ, hfJL⟩ := extend_subset_representatives J K hKJ T.L fK hfK hfKL hJnew
  exact extend_subset_representatives M.remaining J hJsub T.L fJ hfJ hfJL houtside

end ThirdStage
end
end HadwigerConstant.Nguyen
