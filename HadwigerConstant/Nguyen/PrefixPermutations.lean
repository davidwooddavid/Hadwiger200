import HadwigerConstant.Nguyen.FitSequenceIntervals

/-!
# Exact prefix permutations and the uncoloured carry position

The original fit sequence stays fixed. A colouring state permutes only an
initial segment. Swapping the one omitted block part with the next landmark
keeps the tail fixed and leaves exactly the old block minus the omitted part
in the coloured prefix. These identities track actual part indices.
-/

namespace HadwigerConstant.Nguyen

open scoped BigOperators Classical

noncomputable section

/-- Indices strictly before a prefix endpoint. -/
def prefixIndices (n m : ℕ) : Finset (Fin n) := Finset.univ.filter (fun i => i.val < m)

/-- A permutation that fixes the tail maps the original prefix into itself. -/
theorem perm_preserves_prefix {n m : ℕ} (p : Equiv.Perm (Fin n))
    (htail : ∀ i : Fin n, m ≤ i.val → p i = i) (i : Fin n) (hi : i.val < m) :
    (p i).val < m := by
  by_contra hn
  have hp := htail (p i) (Nat.le_of_not_gt hn)
  have heq : p i = i := p.injective hp
  exact hn (by simpa only [heq] using hi)

/-- The prefix is preserved exactly, rather than merely mapped into itself. -/
theorem perm_image_prefix {n m : ℕ} (p : Equiv.Perm (Fin n))
    (htail : ∀ i : Fin n, m ≤ i.val → p i = i) :
    (prefixIndices n m).image p = prefixIndices n m := by
  apply Finset.eq_of_subset_of_card_le
  · intro j hj
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hj
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      perm_preserves_prefix p htail i (Finset.mem_filter.mp hi).2⟩
  · rw [Finset.card_image_of_injective _ p.injective]

/-- Every prefix weight is exactly retained by a tail-fixing permutation. -/
theorem sum_prefix_permuted {n m : ℕ} (p : Equiv.Perm (Fin n))
    (htail : ∀ i : Fin n, m ≤ i.val → p i = i) (F : Fin n → ℕ) :
    (∑ i ∈ prefixIndices n m, F (p i)) = ∑ i ∈ prefixIndices n m, F i := by
  rw [← Finset.sum_image (fun _ _ _ _ h => p.injective h), perm_image_prefix p htail]

/-- Exchange two current positions without changing the identity of any part. -/
def swapPositions {n : ℕ} (p : Equiv.Perm (Fin n)) (omitted last : Fin n) : Equiv.Perm (Fin n) :=
  (Equiv.swap omitted last).trans p

/-- The swap maps the next coloured prefix to exactly the inclusive old
prefix with its one omitted position erased. -/
theorem swap_image_prefix {n : ℕ} (omitted last : Fin n) (hle : omitted.val ≤ last.val) :
    (prefixIndices n last.val).image (Equiv.swap omitted last) =
      (prefixIndices n (last.val + 1)).erase omitted := by
  ext x
  have hmem : x ∈ (prefixIndices n last.val).image (Equiv.swap omitted last) ↔
      Equiv.swap omitted last x ∈ prefixIndices n last.val := by
    constructor
    · intro hx
      obtain ⟨y, hy, hxy⟩ := Finset.mem_image.mp hx
      rw [← hxy, Equiv.swap_apply_self]
      exact hy
    · intro hx
      exact Finset.mem_image.mpr ⟨Equiv.swap omitted last x, hx, by simp⟩
  rw [hmem]
  by_cases hol : omitted = last
  · subst omitted
    simp only [Equiv.swap_self, Equiv.refl_apply, prefixIndices, Finset.mem_filter, Finset.mem_univ,
      true_and, Finset.mem_erase]
    have hne : x ≠ last ↔ x.val ≠ last.val := ⟨fun h heq => h (Fin.ext heq), fun h heq => h (congrArg Fin.val heq)⟩
    rw [hne]
    omega
  · by_cases hxo : x = omitted
    · subst x
      simp [Equiv.swap_apply_left, prefixIndices]
    · by_cases hxl : x = last
      · subst x
        have hlt : omitted.val < last.val := by
          have hne : omitted.val ≠ last.val := fun h => hol (Fin.ext h)
          omega
        have hltFin : omitted < last := hlt
        simp [Equiv.swap_apply_right, prefixIndices, hltFin, Ne.symm hol]
      · rw [Equiv.swap_apply_of_ne_of_ne hxo hxl]
        simp only [prefixIndices, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]
        have hne : x.val ≠ last.val := fun h => hxl (Fin.ext h)
        omega

/-- The actual part chosen as a carry has no more weight than the original
part at its current prefix endpoint, by the original sorted order. -/
theorem CriticalFitSequence.permuted_carry_weight_le
    {V : Type*} [DecidableEq V] {P : Finset V} {weight : V → ℕ} {k : ℕ}
    (Q : CriticalFitSequence P weight k) (p : Equiv.Perm (Fin Q.n)) (a : Fin Q.n)
    (htail : ∀ i : Fin Q.n, a.val < i.val → p i = i) :
    partWeight weight (Q.part (p a)) ≤ partWeight weight (Q.part a) := by
  apply Q.increasing
  have h := perm_preserves_prefix (m := a.val + 1) p
    (fun i hi => htail i (by omega)) a (by omega)
  change (p a).val ≤ a.val
  omega

end

end HadwigerConstant.Nguyen
