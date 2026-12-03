import HadwigerConstant.Separation.Blocks

/-!
# The actual logarithmic round schedule

Residues give min(a,ceil(100log(t)^2)) nonempty balanced blocks.
Unordered pairs of blocks include the diagonal. They give at most R_t
rounds, each small enough for district wovenness, and cover every pair
of labels.
-/

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace HadwigerConstant.Separation
open Graph Arithmetic.RootedTargetParameters Arithmetic.HistoryEstimates
open scoped Classical

noncomputable def blockPairLabels (a m : ℕ) (p : Sym2 (Fin m)) : Finset (Fin a) :=
  p.toFinset.biUnion (residueBlock a m)

lemma blockPairLabels_nonempty {a m : ℕ} (hma : m ≤ a) (p : Sym2 (Fin m)) :
    (blockPairLabels a m p).Nonempty := by
  have hp : p.out.1 ∈ p.toFinset := Sym2.mem_toFinset.mpr (Sym2.out_fst_mem p)
  obtain ⟨v, hv⟩ := residueBlock_nonempty hma p.out.1
  exact ⟨v, Finset.mem_biUnion.mpr ⟨p.out.1, hp, hv⟩⟩

lemma blockPairLabels_card {a m : ℕ} (hm : 0 < m) (p : Sym2 (Fin m)) :
    (blockPairLabels a m p).card ≤ 2 * ⌈(a : ℝ) / m⌉₊ := by
  have hp : p.toFinset.card ≤ 2 := by rw [Sym2.card_toFinset]; split_ifs <;> omega
  calc
    (blockPairLabels a m p).card ≤ ∑ c ∈ p.toFinset, (residueBlock a m c).card := Finset.card_biUnion_le
    _ ≤ ∑ _c ∈ p.toFinset, ⌈(a : ℝ) / m⌉₊ := Finset.sum_le_sum (fun c _ => residueBlock_card hm c)
    _ = p.toFinset.card * ⌈(a : ℝ) / m⌉₊ := by simp
    _ ≤ 2 * ⌈(a : ℝ) / m⌉₊ := Nat.mul_le_mul_right _ hp

/-- The schedule is constructed, rather than added as an input to
separation. It has the exact unordered-pair round count in the paper. -/
noncomputable def blockSchedule (a t : ℕ) (ha : 1 ≤ a) (hat : a ≤ t)
    (ht : Real.exp 740 ≤ (t : ℝ)) : Schedule a t := by
  let M := ⌈100 * (Real.log (t : ℝ)) ^ 2⌉₊
  let m := min a M
  have hlog : 740 ≤ Real.log (t : ℝ) := (Districts.large_t_domain ht).2
  have hden : 0 < 100 * (Real.log (t : ℝ)) ^ 2 := by nlinarith
  have hM : 0 < M := Nat.ceil_pos.mpr hden
  have hm : 0 < m := lt_min (by omega) hM
  have hma : m ≤ a := min_le_left _ _
  have hmM : m ≤ M := min_le_right _ _
  have hSmall : 2 * ⌈(a : ℝ) / m⌉₊ ≤ smallCliqueSize t := by
    by_cases haM : a ≤ M
    · have hmaeq : m = a := min_eq_left haM
      rw [hmaeq, div_self (show (a : ℝ) ≠ 0 by exact_mod_cast (show a ≠ 0 by omega))]
      norm_num
      exact (show 2 ≤ smallCliqueSize t from (by have hs := (small_clique_bounds t ht).1; omega))
    · have hmMeq : m = M := min_eq_right (by omega)
      apply Nat.mul_le_mul_left 2
      apply Nat.ceil_le_ceil
      have hmR : (0 : ℝ) < m := by exact_mod_cast hm
      have hdenM : 100 * (Real.log (t : ℝ)) ^ 2 ≤ (m : ℝ) := by
        rw [hmMeq]
        exact Nat.le_ceil _
      apply (div_le_div_iff₀ hmR hden).mpr
      have hatR : (a : ℝ) ≤ t := by exact_mod_cast hat
      have h₁ := mul_le_mul_of_nonneg_right hatR hden.le
      have h₂ := mul_le_mul_of_nonneg_left hdenM (show (0 : ℝ) ≤ t from Nat.cast_nonneg _)
      nlinarith
  have hCount : (Fintype.card (Sym2 (Fin m)) : ℝ) ≤ historyRounds (Real.log t) := by
    rw [Sym2.card, Fintype.card_fin, Nat.cast_choose_two]
    simp only [Nat.cast_add, Nat.cast_one]
    have hmMR : (m : ℝ) ≤ M := by exact_mod_cast hmM
    have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg _
    have hM0 : (0 : ℝ) ≤ M := Nat.cast_nonneg _
    change ((m : ℝ) + 1) * ((m : ℝ) + 1 - 1) / 2 ≤ (M : ℝ) * ((M : ℝ) + 1) / 2
    nlinarith
  let e := Fintype.equivFin (Sym2 (Fin m))
  refine
    { rounds := Fintype.card (Sym2 (Fin m))
      labels := fun r => blockPairLabels a m (e.symm r)
      nonempty := fun r => blockPairLabels_nonempty hma (e.symm r)
      size := fun r => (blockPairLabels_card hm (e.symm r)).trans hSmall
      bound := hCount
      covers := ?_ }
  intro i j
  let c : Fin m := ⟨i.val % m, Nat.mod_lt _ hm⟩
  let d : Fin m := ⟨j.val % m, Nat.mod_lt _ hm⟩
  let p : Sym2 (Fin m) := Sym2.mk c d
  refine ⟨e p, ?_, ?_⟩
  · rw [e.symm_apply_apply]
    exact Finset.mem_biUnion.mpr ⟨c, by simp [p, Sym2.toFinset_mk_eq], (mem_residueBlock c i).mpr rfl⟩
  · rw [e.symm_apply_apply]
    exact Finset.mem_biUnion.mpr ⟨d, by simp [p, Sym2.toFinset_mk_eq], (mem_residueBlock d j).mpr rfl⟩

assert_no_sorry blockPairLabels_nonempty
assert_no_sorry blockPairLabels_card
assert_no_sorry blockSchedule
#print axioms blockSchedule
end HadwigerConstant.Separation
