import HadwigerConstant.Nguyen.PrefixPermutations

/-!
# Actual vertex unions and weights of permuted prefixes

These identities turn the index permutations in Nguyen Claim4.7 into actual
vertex sets, exact weights and the eventual removed-weight lower bound.
-/

namespace HadwigerConstant.Nguyen

open scoped BigOperators Classical

noncomputable section

universe u

variable {V : Type u} [DecidableEq V]

/-- The actual vertices strictly before the given endpoint in a permuted sequence. -/
def prefixVertices {n : ℕ} (Q : Fin n → Finset V) (p : Equiv.Perm (Fin n)) (m : ℕ) : Finset V :=
  (prefixIndices n m).biUnion (fun i => Q (p i))

omit [DecidableEq V] in
/-- A permutation retains disjointness of all actual parts. -/
theorem permuted_parts_disjoint {n : ℕ} (Q : Fin n → Finset V)
    (hQ : Pairwise fun i j => Disjoint (Q i) (Q j)) (p : Equiv.Perm (Fin n)) :
    Pairwise fun i j => Disjoint (Q (p i)) (Q (p j)) := by
  intro i j hij
  exact hQ (fun h => hij (p.injective h))

/-- Disjoint index families give disjoint actual unions of disjoint parts. -/
theorem biUnion_parts_disjoint {I : Type*} [DecidableEq I] (Q : I → Finset V)
    (hQ : Pairwise fun i j => Disjoint (Q i) (Q j)) (S T : Finset I) (hST : Disjoint S T) :
    Disjoint (S.biUnion Q) (T.biUnion Q) := by
  apply Finset.disjoint_left.mpr
  intro x hx hy
  obtain ⟨i, hi, hxi⟩ := Finset.mem_biUnion.mp hx
  obtain ⟨j, hj, hxj⟩ := Finset.mem_biUnion.mp hy
  have hij : i ≠ j := fun h => Finset.disjoint_left.mp hST hi (h.symm ▸ hj)
  exact Finset.disjoint_left.mp (hQ hij) hxi hxj

/-- The next prefix contains exactly the old prefix and its carry part. -/
theorem prefixVertices_succ {n : ℕ} (Q : Fin n → Finset V) (p : Equiv.Perm (Fin n)) (a : Fin n) :
    prefixVertices Q p (a.val + 1) = prefixVertices Q p a.val ∪ Q (p a) := by
  have hindices : prefixIndices n (a.val + 1) = insert a (prefixIndices n a.val) := by
    ext i
    simp only [prefixIndices, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
    have heq : i = a ↔ i.val = a.val := ⟨fun h => congrArg Fin.val h, Fin.ext⟩
    rw [heq]
    omega
  rw [prefixVertices, hindices, Finset.biUnion_insert]
  exact Finset.union_comm _ _

/-- The carry is disjoint from the actual old coloured prefix. -/
theorem prefixVertices_disjoint_carry {n : ℕ} (Q : Fin n → Finset V)
    (hQ : Pairwise fun i j => Disjoint (Q i) (Q j)) (p : Equiv.Perm (Fin n)) (a : Fin n) :
    Disjoint (prefixVertices Q p a.val) (Q (p a)) := by
  apply Finset.disjoint_left.mpr
  intro x hx hxa
  obtain ⟨i, hi, hxi⟩ := Finset.mem_biUnion.mp hx
  have hia : i ≠ a := by
    intro h
    have hi' := (Finset.mem_filter.mp hi).2
    have heq := congrArg Fin.val h
    omega
  exact Finset.disjoint_left.mp (hQ (fun h => hia (p.injective h))) hxi hxa

/-- The actual weight of a prefix is unchanged by a tail-fixing permutation. -/
theorem CriticalFitSequence.partWeight_prefix_permuted
    {P : Finset V} {weight : V → ℕ} {k : ℕ} (Q : CriticalFitSequence P weight k)
    (p : Equiv.Perm (Fin Q.n)) (m : ℕ) (htail : ∀ i, m ≤ i.val → p i = i) :
    partWeight weight (prefixVertices Q.part p m) = Q.prefixWeight m := by
  unfold prefixVertices partWeight
  rw [Finset.sum_biUnion (fun i _ j _ hij => permuted_parts_disjoint Q.part Q.disjoint p hij)]
  change (∑ i ∈ prefixIndices Q.n m, partWeight weight (Q.part (p i))) = _
  rw [sum_prefix_permuted p htail (fun i => partWeight weight (Q.part i))]
  simp only [prefixIndices, Finset.sum_filter, CriticalFitSequence.prefixWeight]

/-- At a landmark, the actually coloured prefix has at least q_r k weight,
including after every permitted carry swap. -/
theorem CriticalFitSequence.coloured_prefix_weight_ge
    {P : Finset V} {weight : V → ℕ} {k : ℕ} (Q : CriticalFitSequence P weight k)
    (p : Equiv.Perm (Fin Q.n)) (r : Fin Q.landmarkCount)
    (htail : ∀ i, (Q.landmark r).val < i.val → p i = i) :
    Q.landmarkQ r * k ≤ partWeight weight (prefixVertices Q.part p (Q.landmark r).val) := by
  let a := Q.landmark r
  have htotal := Q.partWeight_prefix_permuted p (a.val + 1) (fun i hi => htail i (by omega))
  rw [prefixVertices_succ] at htotal
  change partWeight weight (prefixVertices Q.part p a.val ∪ Q.part (p a)) = _ at htotal
  rw [partWeight, Finset.sum_union (prefixVertices_disjoint_carry Q.part Q.disjoint p a)] at htotal
  have hcarry := Q.permuted_carry_weight_le p a htail
  have horiginal := Q.prefixWeight_succ a
  have hlower := Q.landmark_floor_lower r
  change Q.landmarkQ r * k ≤ _
  change partWeight weight (prefixVertices Q.part p a.val) + partWeight weight (Q.part (p a)) = _ at htotal
  nlinarith

/-- The prefix after the carry swap consists of exactly the old coloured
prefix and the old inclusive block except its one omitted position. -/
theorem prefixVertices_swap {n : ℕ} (Q : Fin n → Finset V) (p : Equiv.Perm (Fin n))
    (a omitted last : Fin n) (hao : a ≤ omitted) (hol : omitted ≤ last) :
    prefixVertices Q (swapPositions p omitted last) last.val =
      prefixVertices Q p a.val ∪ ((Finset.Icc a last).erase omitted).biUnion (fun i => Q (p i)) := by
  have hindices : (prefixIndices n (last.val + 1)).erase omitted =
      prefixIndices n a.val ∪ (Finset.Icc a last).erase omitted := by
    ext i
    simp only [prefixIndices, Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_union, Finset.mem_Icc, Fin.le_iff_val_le_val]
    have heq : i ≠ omitted ↔ i.val ≠ omitted.val :=
      ⟨fun h heq => h (Fin.ext heq), fun h heq => h (congrArg Fin.val heq)⟩
    rw [heq]
    change a.val ≤ omitted.val at hao
    change omitted.val ≤ last.val at hol
    omega
  change (prefixIndices n last.val).biUnion (fun i => Q (p (Equiv.swap omitted last i))) = _
  rw [← Finset.image_biUnion (f := Equiv.swap omitted last) (s := prefixIndices n last.val)
    (t := fun i => Q (p i)), swap_image_prefix omitted last hol, hindices, Finset.union_biUnion]
  rfl

end

end HadwigerConstant.Nguyen
