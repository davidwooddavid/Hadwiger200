import Mathlib

/-!
# Counting ends in the junction-star construction

These are the exact counts in the proof of Lemma `root:junctionstars`
(10.4). A part of size `r` contributes `r-1` linkage pairs and, when
non-singleton, `r-2` extra star neighbours. Singleton protection uses
one additional vertex exactly when the singleton count is odd.
-/

set_option autoImplicit false

namespace HadwigerConstant.JunctionStarCounts

variable {I : Type*} [Fintype I]

/-- Total terminal count `N` in Lemma10.4. -/
def terminals (size : I → ℕ) : ℕ := ∑ i, size i

/-- The count of singleton parts in Lemma10.4. -/
def singletons (size : I → ℕ) : ℕ :=
  (Finset.univ.filter fun i => size i = 1).card

/-- The number of additional star neighbours chosen in Lemma10.4. -/
def extraNeighbours (size : I → ℕ) : ℕ :=
  ∑ i, if 2 ≤ size i then size i - 2 else 0

/-- The exact number `k` of endpoint pairs in Lemma10.4. -/
def pairBudget (size : I → ℕ) : ℕ :=
  terminals size - Fintype.card I + (singletons size + 1) / 2

/-- Every nonempty part contributes one base terminal, so `N>=g` in
the natural subtraction used to define `d=N-g` in Lemma10.4. -/
theorem part_count_le_terminals (size : I → ℕ) (hpos : ∀ i, 1 ≤ size i) :
    Fintype.card I ≤ terminals size := by
  simpa [terminals] using Finset.sum_le_sum (s := Finset.univ) (fun i _ => hpos i)

/-- The sum of the non-singleton path counts is `N-g`, as in Lemma10.4.
Singleton parts contribute zero to this sum. -/
theorem sum_excess (size : I → ℕ) (hpos : ∀ i, 1 ≤ size i) :
    (∑ i, (size i - 1)) = terminals size - Fintype.card I := by
  rw [Finset.sum_tsub_distrib Finset.univ (fun i (_ : i ∈ Finset.univ) => hpos i)]
  simp [terminals]

/-- Exact count before the possible extra singleton-protection vertex.
This is the count of all original terminals and all selected neighbours. -/
theorem terminals_add_neighbours (size : I → ℕ) (hpos : ∀ i, 1 ≤ size i) :
    terminals size + extraNeighbours size =
      2 * (terminals size - Fintype.card I) + singletons size := by
  classical
  have heach (i : I) : size i + (if 2 ≤ size i then size i - 2 else 0) =
      2 * (size i - 1) + (if size i = 1 then 1 else 0) := by
    have h := hpos i
    split_ifs <;> omega
  have hsum := Finset.sum_congr (s₁ := Finset.univ) rfl (fun i _ => heach i)
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at hsum
  rw [sum_excess size hpos] at hsum
  simpa [terminals, extraNeighbours, singletons, Finset.sum_boole] using hsum

/-- Pairing the singleton terminals uses precisely one extra end when
their count is odd. This arithmetic is the parity step in Lemma10.4. -/
theorem singleton_padding (g : ℕ) : g + g % 2 = 2 * ((g + 1) / 2) := by omega

/-- The exact eventual-end count `2k` in the greedy selection argument
of Lemma10.4, including the odd singleton's extra vertex. -/
theorem exact_endpoint_count (size : I → ℕ) (hpos : ∀ i, 1 ≤ size i) :
    terminals size + extraNeighbours size + singletons size % 2 = 2 * pairBudget size := by
  rw [terminals_add_neighbours size hpos]
  have h := singleton_padding (singletons size)
  dsimp [pairBudget]
  omega

/-- In particular `N<=2k`, as used to choose the odd singleton's extra
vertex and to ensure enough ends for the padded linkage in Lemma10.4. -/
theorem terminals_le_twice_pairBudget (size : I → ℕ) (hpos : ∀ i, 1 ≤ size i) :
    terminals size ≤ 2 * pairBudget size := by
  have h := exact_endpoint_count size hpos
  omega

end HadwigerConstant.JunctionStarCounts
