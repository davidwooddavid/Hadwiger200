import HadwigerConstant.Nguyen.PrefixVertices

/-!
# The actual inclusive block at consecutive landmarks

The current carry may be a different original part. Its weight cannot
increase the block total. These bounds supply every cardinal and weight
hypothesis of the already checked palette-overlap construction.
-/

namespace HadwigerConstant.Nguyen

open scoped BigOperators Classical

noncomputable section

universe u

variable {V : Type u} [DecidableEq V] {P : Finset V} {weight : V → ℕ} {k : ℕ}

/-- The actual positions in an inclusive landmark block. -/
abbrev IndexBlock {n : ℕ} (a b : Fin n) := ↥(Finset.Icc a b)

/-- The inclusive block has exactly one more part than its endpoint difference. -/
theorem indexBlock_card {n : ℕ} (a b : Fin n) (hab : a ≤ b) :
    Fintype.card (IndexBlock a b) = b.val - a.val + 1 := by
  rw [Fintype.card_coe, Fin.card_Icc]
  change a.val ≤ b.val at hab
  omega

/-- Consecutive critical landmarks give a block of at least three parts. -/
theorem CriticalFitSequence.landmarkBlock_card_ge_three (Q : CriticalFitSequence P weight k)
    (hk : 1 ≤ k) (r t : Fin Q.landmarkCount) (hrt : t.val = r.val + 1) :
    3 ≤ Fintype.card (IndexBlock (Q.landmark r) (Q.landmark t)) := by
  have hgap := (Q.adjacent_landmark_gap hk r t hrt).2
  have hlt := Q.landmark_strictMono (show r < t by change r.val < t.val; omega)
  rw [indexBlock_card _ _ hlt.le]
  omega

/-- Every current block part has no larger weight than its original part
at the same position. The tail is fixed and sortedness controls the carry. -/
theorem CriticalFitSequence.current_block_weight_le (Q : CriticalFitSequence P weight k)
    (p : Equiv.Perm (Fin Q.n)) (a b : Fin Q.n)
    (htail : ∀ i, a.val < i.val → p i = i) :
    (∑ i : IndexBlock a b, partWeight weight (Q.part (p i.val))) ≤ Q.intervalWeight a.val b.val := by
  have hpoint (i : IndexBlock a b) : partWeight weight (Q.part (p i.val)) ≤ partWeight weight (Q.part i.val) := by
    have hi := (Finset.mem_Icc.mp i.property).1
    by_cases hia : i.val = a
    · rw [hia]
      exact Q.permuted_carry_weight_le p a htail
    · have hlt : a.val < i.val.val := by
        change a.val ≤ i.val.val at hi
        have hne : i.val.val ≠ a.val := fun h => hia (Fin.ext h)
        omega
      rw [htail i.val hlt]
  have hsum := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => hpoint i)
  have hindices : Finset.Icc a b = Finset.univ.filter (fun i : Fin Q.n => a.val ≤ i.val ∧ i.val ≤ b.val) := by
    ext i
    simp only [Finset.mem_Icc, Finset.mem_filter, Finset.mem_univ, true_and, Fin.le_iff_val_le_val]
  calc
    _ ≤ ∑ i : IndexBlock a b, partWeight weight (Q.part i.val) := hsum
    _ = ∑ i ∈ Finset.Icc a b, partWeight weight (Q.part i) := Finset.sum_coe_sort (Finset.Icc a b) (fun i => partWeight weight (Q.part i))
    _ = _ := by rw [hindices, Finset.sum_filter]; rfl

/-- The exact current-block weight inequality required by palette overlap,
with the actual block subtype cardinality in its coefficient. -/
theorem CriticalFitSequence.current_landmark_block_weight (Q : CriticalFitSequence P weight k)
    (hk : 1 ≤ k) (p : Equiv.Perm (Fin Q.n)) (r t : Fin Q.landmarkCount)
    (hrt : t.val = r.val + 1)
    (htail : ∀ i, (Q.landmark r).val < i.val → p i = i) :
    (∑ i : IndexBlock (Q.landmark r) (Q.landmark t), partWeight weight (Q.part (p i.val))) <
      (Fintype.card (IndexBlock (Q.landmark r) (Q.landmark t)) - 1) * k := by
  have hlt := Q.landmark_strictMono (show r < t by change r.val < t.val; omega)
  have hbound := (Q.current_block_weight_le p (Q.landmark r) (Q.landmark t) htail).trans_lt
    (Q.adjacent_landmark_weight hk r t hrt)
  simpa only [indexBlock_card _ _ hlt.le, Nat.add_sub_cancel] using hbound

end

end HadwigerConstant.Nguyen
