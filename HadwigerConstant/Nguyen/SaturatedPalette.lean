import HadwigerConstant.Nguyen.ThirdStage
import HadwigerConstant.Nguyen.PrecolouredIntersections

/-! # The one-index saving in Nguyen Claim4.10 -/

namespace HadwigerConstant.Nguyen

open Graph Extraction
open scoped BigOperators Classical
noncomputable section
universe u
variable {V : Type u} [DecidableEq V] {G : SimpleGraph V} {C : Finset ℕ}
  {U : Finset V} {k m : ℕ} {D : ChromaticContext G C U k m}
  {M : MaximalStage D}

namespace ThirdStage
variable (T : ThirdStage M)

/-- In the only saturated case, some zero-t part has the extra available
colour required to retain the sharp +2 in Nguyen's chromatic threshold. -/
theorem saturated_good_zero (hm : m ≤ C.card - 2 * k + 2)
    (hlarge : C.card - 2 * k + 1 < M.remaining.card) :
    ∃ i ∈ M.remaining, D.t i = 0 ∧ M.remaining.card ≤ (T.L i).card := by
  have hC := D.palette
  have hk := D.positive
  have hIcard : M.remaining.card = m := by
    have hle := Finset.card_le_univ M.remaining
    simp only [Fintype.card_fin] at hle
    omega
  have hmexact : m = C.card - 2 * k + 2 := by omega
  have hIuniv : M.remaining = Finset.univ :=
    Finset.eq_of_subset_of_card_le (Finset.subset_univ _) (by simpa only [Finset.card_univ,
      Fintype.card_fin] using hIcard.ge)
  have hiAll (i : Fin m) : i ∈ M.remaining := by rw [hIuniv]; exact Finset.mem_univ _
  by_contra hn
  have hpoint (i : Fin m) : D.tau + (D.template.precoloured ∩ D.originalClass i).card +
      forbiddenWeight D.template.forbidden (D.uncoloured i) / k ≤ D.x i + 1 := by
    by_cases ht : D.t i = 0
    · have hL : (T.L i).card < M.remaining.card := by
        by_contra hnot
        exact hn ⟨i, hiAll i, ht, Nat.le_of_not_gt hnot⟩
      have hpalette := T.final_palette_lower i (hiAll i)
      have hy := (D.data i).y_eq_x_of_t_zero ht
      change T.y i = D.x i at hy
      rw [hy] at hpalette
      omega
    · have hti : 1 ≤ D.t i := by omega
      have hsum : D.t i ≤ M.s1 := Finset.single_le_sum (fun j _ => Nat.zero_le (D.t j)) (hiAll i)
      have hres := M.residual_weight_lower i (hiAll i)
      have hscale := Nat.mul_le_mul_right ((C.card - 3 * k) + D.tau + M.s1 +
        (D.template.precoloured ∩ D.originalClass i).card + D.q i) hti
      simp only [one_mul] at hscale
      have hbase := hscale.trans hres
      have hqt := (D.data i).q_add_t
      change D.q i + D.t i = forbiddenWeight D.template.forbidden (D.uncoloured i) / k at hqt
      omega
  have hsum := Finset.sum_le_sum (fun (i : Fin m) (_ : i ∈ Finset.univ) => hpoint i)
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, smul_eq_mul, mul_one] at hsum
  rw [D.sum_precoloured_intersections] at hsum
  change m * D.tau + D.template.precoloured.card + D.p ≤ (∑ i : Fin m, D.x i) + m at hsum
  have htau := D.tau_positive
  have hbudget := D.exact_budget
  have hx := D.sum_x_lt
  have hmk : k + 1 ≤ m := by omega
  have hprod := Nat.mul_le_mul_right (D.tau - 1) hmk
  have htauOne : D.tau - 1 + 1 = D.tau := by omega
  nlinarith

/-- Full Claim4.10, including the actual chosen subset and all its
containment, size and omitted-list guarantees. -/
theorem exists_smaller_palette_core (hm : m ≤ C.card - 2 * k + 2) :
    ∃ J : Finset (Fin m), J ⊆ M.remaining ∧
      (∀ i ∈ M.remaining, 0 < D.t i → i ∈ J) ∧
      J.card ≤ C.card - 2 * k + 1 ∧
      ∀ i ∈ M.remaining, i ∉ J → M.remaining.card ≤ (T.L i).card := by
  by_cases hsmall : M.remaining.card ≤ C.card - 2 * k + 1
  · exact ⟨M.remaining, Finset.Subset.refl _, fun i hi _ => hi, hsmall,
      fun i hi hnot => False.elim (hnot hi)⟩
  · obtain ⟨i, hi, hti, hLi⟩ := T.saturated_good_zero hm (Nat.lt_of_not_ge hsmall)
    refine ⟨M.remaining.erase i, Finset.erase_subset _ _, ?_, ?_, ?_⟩
    · intro j hj htj
      have hji : j ≠ i := by intro h; subst j; omega
      exact Finset.mem_erase.mpr ⟨hji, hj⟩
    · rw [Finset.card_erase_of_mem hi]
      have hle := Finset.card_le_univ M.remaining
      simp only [Fintype.card_fin] at hle
      omega
    · intro j hj hjnot
      have hji : j = i := by
        by_contra hn
        exact hjnot (Finset.mem_erase.mpr ⟨hn, hj⟩)
      simpa only [hji] using hLi

end ThirdStage
end
end HadwigerConstant.Nguyen
