import Mathlib

/-!
# The terminal-partition count in Lemma `root:groupattachment`

These are the two elementary counting inequalities in equation
`root:junctioncount` (equation (32) of the pinned manuscript).  They concern
only the terminal partition, before a host or a junction is constructed.
The graph-theoretic attachment conclusion is not proved in this file.
-/

set_option autoImplicit false

namespace HadwigerConstant

/-- The junction linkedness budget in Lemma `root:groupattachment`.
For a natural `g₁`, `(g₁ + 1) / 2` is `⌈g₁ / 2⌉`. -/
def junctionBudget (M a g g₁ : ℕ) : ℕ :=
  M + a - g + (g₁ + 1) / 2

/-- Lower half of `root:junctioncount`, after augmenting the designated parts.
The hypotheses say that the augmented partition has no empty part and that
all parts other than its `g₁` singletons have at least two elements. -/
theorem junctionBudget_lower (M a g g₁ : ℕ)
    (hparts : g ≤ M + a) (haug : 2 * g ≤ M + a + g₁) :
    M + a ≤ 2 * junctionBudget M a g g₁ := by
  unfold junctionBudget
  omega

/-- Upper half of `root:junctioncount`.  The size bound is on the original
parts, all of which have size at most four, rather than on the augmented parts. -/
theorem junctionBudget_upper (M a g g₁ : ℕ)
    (hparts : g ≤ M + a) (hsize : M + 3 * g₁ ≤ 4 * g) :
    junctionBudget M a g g₁ ≤ (3 * M + 3) / 4 + a := by
  unfold junctionBudget
  omega

section FinitePartition

variable {ι : Type*} [Fintype ι]

/-- The total number of terminals, expressed through the sizes of the parts. -/
def terminalCount (size : ι → ℕ) : ℕ := ∑ i, size i

/-- The singleton parts that are not designated. -/
noncomputable def undesignatedSingletons (size : ι → ℕ) (D : Finset ι) : Finset ι := by
  classical
  exact Finset.univ.filter fun i => size i = 1 ∧ i ∉ D

/-- A partition into nonempty parts has at least as many terminals as parts. -/
theorem partCount_le_terminalCount (size : ι → ℕ) (hpos : ∀ i, 1 ≤ size i) :
    Fintype.card ι ≤ terminalCount size := by
  simpa [terminalCount] using
    (Finset.sum_le_sum (s := Finset.univ) fun i _ => hpos i)

/-- The original-partition size inequality used for the upper junction count. -/
theorem original_size_bound (size : ι → ℕ) (D : Finset ι)
    (hsize : ∀ i, size i ≤ 4) :
    terminalCount size + 3 * (undesignatedSingletons size D).card ≤
      4 * Fintype.card ι := by
  classical
  have point : ∀ i, size i + 3 * (if size i = 1 ∧ i ∉ D then 1 else 0) ≤ 4 := by
    intro i
    split_ifs with h
    · rcases h with ⟨h, _⟩
      omega
    · simpa using hsize i
  have total := Finset.sum_le_sum (s := Finset.univ) fun i _ => point i
  simpa [terminalCount, undesignatedSingletons, Finset.sum_add_distrib,
    Finset.sum_ite, Nat.mul_comm] using total

/-- After adding one new element to each designated part, every part has
at least two elements except the undesignated singleton parts. -/
theorem augmented_size_bound (size : ι → ℕ) (D : Finset ι)
    (hpos : ∀ i, 1 ≤ size i) :
    2 * Fintype.card ι ≤
      terminalCount size + D.card + (undesignatedSingletons size D).card := by
  classical
  have point : ∀ i, 2 ≤ size i + (if i ∈ D then 1 else 0) +
      (if size i = 1 ∧ i ∉ D then 1 else 0) := by
    intro i
    have hp := hpos i
    by_cases hd : i ∈ D
    · simp only [hd, not_true_eq_false, and_false, ite_false, ite_true, Nat.add_zero]
      omega
    · by_cases hs : size i = 1
      · simp [hd, hs]
      · have hs₂ : 2 ≤ size i := by omega
        simpa [hd, hs] using hs₂
  have total := Finset.sum_le_sum (s := Finset.univ) fun i _ => point i
  simpa [terminalCount, undesignatedSingletons, Finset.sum_add_distrib,
    Finset.sum_boole, Nat.mul_comm] using total

/-- Equation `root:junctioncount` for the sizes of an arbitrary terminal
partition into nonempty parts of size at most four. -/
theorem terminal_partition_junction_bounds (size : ι → ℕ) (D : Finset ι)
    (hpos : ∀ i, 1 ≤ size i) (hsize : ∀ i, size i ≤ 4) :
    let M := terminalCount size
    let a := D.card
    let g := Fintype.card ι
    let g₁ := (undesignatedSingletons size D).card
    M + a ≤ 2 * junctionBudget M a g g₁ ∧
      junctionBudget M a g g₁ ≤ (3 * M + 3) / 4 + a := by
  dsimp
  have hp : Fintype.card ι ≤ terminalCount size + D.card :=
    (partCount_le_terminalCount size hpos).trans (Nat.le_add_right ..)
  exact ⟨junctionBudget_lower _ _ _ _ hp (augmented_size_bound size D hpos),
    junctionBudget_upper _ _ _ _ hp (original_size_bound size D hsize)⟩

end FinitePartition

end HadwigerConstant
