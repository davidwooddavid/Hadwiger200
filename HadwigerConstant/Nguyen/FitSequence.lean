import HadwigerConstant.Nguyen.FitSequencePartition

/-!
# Critical increasing fit sequences

Nguyen's Claim4.6 is obtained by sorting a minimum fit partition.
All original vertices and exact weights are retained. The pairwise
weight bound is stronger than the no-consecutive-non-jumps condition
and will be used to prove that condition from prefix floors.
-/

set_option autoImplicit false
namespace HadwigerConstant.Nguyen
open scoped BigOperators Classical
universe u
variable {V : Type u} [DecidableEq V]

/-- The actual finite sequence underlying Claim4.6, with a Fin-indexed
view suitable for the subsequent prefix permutations. -/
structure CriticalFitSequence (P : Finset V) (weight : V → ℕ) (k : ℕ) where
  n : ℕ
  positive : 0 < n
  part : Fin n → Finset V
  nonempty : ∀ i, (part i).Nonempty
  subset : ∀ i, part i ⊆ P
  disjoint : Pairwise fun i j => Disjoint (part i) (part j)
  cover : Finset.univ.biUnion part = P
  fit : ∀ i, partWeight weight (part i) < k
  increasing : Monotone fun i => partWeight weight (part i)
  pair_weight : ∀ i j, i ≠ j → k ≤ partWeight weight (part i) + partWeight weight (part j)

/-- Claim4.6's existence statement, with no discarded vertices and exact
original part weights. -/
theorem exists_critical_fit_sequence (P : Finset V) (weight : V → ℕ) (k : ℕ)
    (hP : P.Nonempty) (hweight : ∀ v ∈ P, weight v < k) :
    Nonempty (CriticalFitSequence P weight k) := by
  classical
  obtain ⟨Q, hfit, hpair⟩ := exists_minimum_fit_partition P weight k hweight
  let r : Finset V → Finset V → Prop := fun A B => partWeight weight A ≤ partWeight weight B
  letI : IsTrans (Finset V) r := ⟨fun _ _ _ => Nat.le_trans⟩
  letI : Std.Total r := ⟨fun A B => Nat.le_total _ _⟩
  let L := Q.parts.toList.mergeSort (fun A B => decide (r A B))
  have hperm : L.Perm Q.parts.toList := List.mergeSort_perm _ _
  have hmem (A : Finset V) : A ∈ L ↔ A ∈ Q.parts := hperm.mem_iff.trans Finset.mem_toList
  have hget (i : Fin L.length) : L.get i ∈ Q.parts := (hmem _).mp (List.get_mem _ _)
  have hnodup : L.Nodup := hperm.nodup_iff.mpr (Finset.nodup_toList _)
  have hsorted : L.Pairwise r := List.pairwise_mergeSort' r Q.parts.toList
  have hpos : 0 < L.length := by
    obtain ⟨v, hv⟩ := hP
    obtain ⟨A, hA, _⟩ := Q.exists_mem hv
    exact List.length_pos_of_mem ((hmem A).mpr hA)
  refine ⟨{
    n := L.length
    positive := hpos
    part := L.get
    nonempty := fun i => Q.nonempty_of_mem_parts (hget i)
    subset := fun i => Q.subset (hget i)
    disjoint := ?_
    cover := ?_
    fit := fun i => hfit _ (hget i)
    increasing := ?_
    pair_weight := ?_ }⟩
  · intro i j hij
    exact Q.disjoint (hget i) (hget j) (fun heq => hij (hnodup.injective_get heq))
  · ext v
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨i, hi⟩
      exact Q.subset (hget i) hi
    · intro hv
      obtain ⟨A, hA, hvA⟩ := Q.exists_mem hv
      obtain ⟨i, hi⟩ := List.mem_iff_get.mp ((hmem A).mpr hA)
      exact ⟨i, hi.symm ▸ hvA⟩
  · intro i j hij
    rcases Fin.eq_or_lt_of_le hij with rfl | hlt
    · exact Nat.le_refl _
    · exact hsorted.rel_get_of_lt hlt
  · intro i j hij
    exact hpair _ (hget i) _ (hget j) (fun heq => hij (hnodup.injective_get heq))

namespace CriticalFitSequence

/-- The exact prefix weight, before the part at index m. -/
def prefixWeight {P : Finset V} {weight : V → ℕ} {k : ℕ}
    (Q : CriticalFitSequence P weight k) (m : ℕ) : ℕ :=
  ∑ i : Fin Q.n, if i.val < m then partWeight weight (Q.part i) else 0

@[simp] theorem prefixWeight_zero {P : Finset V} {weight : V → ℕ} {k : ℕ}
    (Q : CriticalFitSequence P weight k) : Q.prefixWeight 0 = 0 := by simp [prefixWeight]

/-- Every vertex contributes to precisely one original part. -/
theorem sum_partWeight {P : Finset V} {weight : V → ℕ} {k : ℕ}
    (Q : CriticalFitSequence P weight k) :
    (∑ i : Fin Q.n, partWeight weight (Q.part i)) = partWeight weight P := by
  have hdisj : (↑(Finset.univ : Finset (Fin Q.n)) : Set (Fin Q.n)).PairwiseDisjoint Q.part :=
    fun i _ j _ hij => Q.disjoint hij
  have hsum : partWeight weight (Finset.univ.biUnion Q.part) =
      ∑ i : Fin Q.n, partWeight weight (Q.part i) :=
    Finset.sum_biUnion hdisj
  rw [Q.cover] at hsum
  exact hsum.symm

@[simp] theorem prefixWeight_full {P : Finset V} {weight : V → ℕ} {k : ℕ}
    (Q : CriticalFitSequence P weight k) : Q.prefixWeight Q.n = partWeight weight P := by
  simpa only [prefixWeight, Fin.is_lt, ↓reduceIte] using Q.sum_partWeight

end CriticalFitSequence
end HadwigerConstant.Nguyen
