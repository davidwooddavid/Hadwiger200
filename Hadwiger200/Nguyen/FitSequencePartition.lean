import Mathlib

/-!
# Minimum fit partitions for Nguyen's Claim4.6

The proof starts with singleton parts and minimises the number of parts
of weight less than k. Any two distinct parts of this minimum partition
have combined weight at least k. Sorting these parts therefore gives
Nguyen's critical increasing fit sequence. This is the minimum-partition
form of the merge-and-sort proof of Claim4.6, not an assumed partition.
-/

set_option autoImplicit false
namespace HadwigerConstant.Nguyen
open scoped BigOperators Classical
universe u
variable {V : Type u} [DecidableEq V]

/-- The exact total forbidden-colour weight of a finite vertex part. -/
def partWeight (weight : V → ℕ) (Q : Finset V) : ℕ := ∑ v ∈ Q, weight v

/-- All parts of a fit partition have weight strictly smaller than k. -/
def IsFitPartition (weight : V → ℕ) (k : ℕ) {P : Finset V}
    (Q : Finpartition P) : Prop := ∀ A ∈ Q.parts, partWeight weight A < k

/-- Merge two distinct parts of a genuine partition. -/
noncomputable def mergeFitParts {P : Finset V} (Q : Finpartition P)
    (A B : Finset V) (hA : A ∈ Q.parts) (hB : B ∈ Q.parts) (_hAB : A ≠ B) :
    Finpartition P where
  parts := insert (A ∪ B) ((Q.parts.erase A).erase B)
  supIndep := by
    rw [Finset.supIndep_iff_pairwiseDisjoint]
    intro C hC D hD hCD
    simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_erase] at hC hD
    rcases hC with rfl | ⟨hCB, hCA, hC⟩
    · rcases hD with heq | ⟨hDB, hDA, hD⟩
      · exact (hCD heq.symm).elim
      · exact Finset.disjoint_union_left.mpr
          ⟨Q.disjoint hA hD hDA.symm, Q.disjoint hB hD hDB.symm⟩
    · rcases hD with rfl | ⟨hDB, hDA, hD⟩
      · exact Finset.disjoint_union_right.mpr
          ⟨Q.disjoint hC hA hCA, Q.disjoint hC hB hCB⟩
      · exact Q.disjoint hC hD hCD
  sup_parts := by
    ext v
    simp only [Finset.mem_sup, Finset.mem_insert, Finset.mem_erase, id_eq]
    constructor
    · rintro ⟨C, (rfl | ⟨hCB, hCA, hC⟩), hv⟩
      · rcases Finset.mem_union.mp hv with hv | hv
        · exact Q.subset hA hv
        · exact Q.subset hB hv
      · exact Q.subset hC hv
    · intro hv
      obtain ⟨C, hC, hvC⟩ := Q.exists_mem hv
      by_cases hCA : C = A
      · subst C
        exact ⟨A ∪ B, Or.inl rfl, Finset.mem_union_left _ hvC⟩
      · by_cases hCB : C = B
        · subst C
          exact ⟨A ∪ B, Or.inl rfl, Finset.mem_union_right _ hvC⟩
        · exact ⟨C, Or.inr ⟨hCB, hCA, hC⟩, hvC⟩
  bot_notMem := by
    simp only [Finset.mem_insert, Finset.mem_erase, not_or]
    constructor
    · intro h
      have ha : A = ∅ := Finset.union_eq_empty.mp h.symm |>.1
      exact Q.ne_empty hA ha
    · intro h
      exact Q.empty_notMem_parts h.2.2

/-- Merging two distinct parts strictly decreases their number. -/
theorem mergeFitParts_card_lt {P : Finset V} (Q : Finpartition P)
    (A B : Finset V) (hA : A ∈ Q.parts) (hB : B ∈ Q.parts) (hAB : A ≠ B) :
    (mergeFitParts Q A B hA hB hAB).parts.card < Q.parts.card := by
  have hB' : B ∈ Q.parts.erase A := Finset.mem_erase.mpr ⟨hAB.symm, hB⟩
  have h1 := Finset.card_erase_add_one hA
  have h2 := Finset.card_erase_add_one hB'
  have h3 := Finset.card_insert_le (A ∪ B) ((Q.parts.erase A).erase B)
  change (insert (A ∪ B) ((Q.parts.erase A).erase B)).card < Q.parts.card
  omega

/-- A merge remains fit whenever the two old part weights sum to less
than k. Disjointness makes this the exact weight of their union. -/
theorem mergeFitParts_fit {P : Finset V} (weight : V → ℕ) (k : ℕ)
    (Q : Finpartition P) (hfit : IsFitPartition weight k Q)
    (A B : Finset V) (hA : A ∈ Q.parts) (hB : B ∈ Q.parts) (hAB : A ≠ B)
    (hsmall : partWeight weight A + partWeight weight B < k) :
    IsFitPartition weight k (mergeFitParts Q A B hA hB hAB) := by
  intro C hC
  change C ∈ insert (A ∪ B) ((Q.parts.erase A).erase B) at hC
  rcases Finset.mem_insert.mp hC with rfl | hC
  · change (∑ v ∈ A ∪ B, weight v) < k
    have hd : Disjoint A B := Q.disjoint hA hB hAB
    rw [Finset.sum_union hd]
    exact hsmall
  · exact hfit C (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hC))

/-- Claim4.6's finite minimisation, starting with the singleton partition.
The stronger pairwise weight bound implies criticality after sorting. -/
theorem exists_minimum_fit_partition (P : Finset V) (weight : V → ℕ) (k : ℕ)
    (hweight : ∀ v ∈ P, weight v < k) :
    ∃ Q : Finpartition P, IsFitPartition weight k Q ∧
      ∀ A ∈ Q.parts, ∀ B ∈ Q.parts, A ≠ B →
        k ≤ partWeight weight A + partWeight weight B := by
  classical
  have hbot : IsFitPartition weight k (⊥ : Finpartition P) := by
    intro A hA
    rw [Finpartition.parts_bot] at hA
    obtain ⟨v, hv, rfl⟩ := Finset.mem_map.mp hA
    simpa [partWeight] using hweight v hv
  let Fit := {Q : Finpartition P // IsFitPartition weight k Q}
  letI : Nonempty Fit := ⟨⟨⊥, hbot⟩⟩
  let Q : Fit := Function.argmin (fun Q : Fit => Q.val.parts.card)
  refine ⟨Q.val, Q.property, ?_⟩
  intro A hA B hB hAB
  by_contra hle
  have hsmall : partWeight weight A + partWeight weight B < k := Nat.lt_of_not_ge hle
  let R : Fit := ⟨mergeFitParts Q.val A B hA hB hAB,
    mergeFitParts_fit weight k Q.val Q.property A B hA hB hAB hsmall⟩
  have hmin := Function.argmin_le (fun Q : Fit => Q.val.parts.card) R
  have hstrict := mergeFitParts_card_lt Q.val A B hA hB hAB
  exact (not_lt_of_ge hmin) hstrict

end HadwigerConstant.Nguyen
