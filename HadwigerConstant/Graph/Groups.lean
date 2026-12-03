import HadwigerConstant.Graph.MinorTransport

/-!
# Groups of terminals and group-wovenness

This file implements the group-wovenness definition at the start of
Section 10, before Lemma `root:protected-spares`. Indices are finite
labels and terminal groups are nonempty disjoint sets of at most four
vertices. Group-wovenness is a property to be supplied or proved by a
later theorem. It is not asserted for an arbitrary graph.
-/

set_option autoImplicit false

namespace HadwigerConstant.Graph

universe u
variable {V : Type u}

/-- Nonempty disjoint terminal groups of size at most four, in the
definition of group-wovenness in Section 10. -/
structure TerminalGroups (V : Type u) [DecidableEq V] (I : Type)
    [Fintype I] [DecidableEq I] where
  terminals : I → Finset V
  nonempty : ∀ i, (terminals i).Nonempty
  disjoint : Pairwise fun i j => Disjoint (terminals i) (terminals j)
  size_le_four : ∀ i, (terminals i).card ≤ 4

namespace TerminalGroups

variable [DecidableEq V] {I : Type} [Fintype I] [DecidableEq I]

/-- The number of terminals in Section 10. Disjointness makes this
the cardinality of their union. -/
def terminalCount (T : TerminalGroups V I) : ℕ := ∑ i, (T.terminals i).card

/-- The sum-count convention equals the size of the terminal union in
the paper's partition-based definition of group-wovenness. -/
theorem card_union (T : TerminalGroups V I) :
    (Finset.univ.biUnion T.terminals).card = T.terminalCount := by
  rw [Finset.card_biUnion (fun i _ j _ hij => T.disjoint hij)]
  rfl

/-- The exact terminal budget displayed in Lemma `root:groupports`. -/
theorem three_four_budget (n a : ℕ) (ha : a ≤ n) :
    3 * a + 4 * (n - a) = 4 * n - a := by omega

/-- At most three terminals in designated groups and four in every
other group give the `4n-a` budget of Lemma `root:groupports`, even when
fewer than `n` original groups meet the piece. -/
theorem terminalCount_le_four_sub (T : TerminalGroups V I) (A : Finset I)
    (hthree : ∀ i ∈ A, (T.terminals i).card ≤ 3) (n : ℕ)
    (hindices : Fintype.card I ≤ n) : T.terminalCount ≤ 4 * n - A.card := by
  classical
  have heach (i : I) : (T.terminals i).card + (if i ∈ A then 1 else 0) ≤ 4 := by
    by_cases hi : i ∈ A
    · simp only [if_pos hi]
      have h := hthree i hi
      omega
    · simpa [hi] using T.size_le_four i
  have hsum := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => heach i)
  rw [Finset.sum_add_distrib] at hsum
  have hindicator : (∑ i, if i ∈ A then (1 : ℕ) else 0) = A.card := by simp
  rw [hindicator] at hsum
  simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul] at hsum
  dsimp [terminalCount]
  omega

end TerminalGroups

/-- Realising the terminal groups by connected disjoint sets, with
pairwise adjacency on exactly the designated index set as in Section 10. -/
structure GroupRealisation [DecidableEq V] {I : Type} [Fintype I] [DecidableEq I]
    (G : SimpleGraph V) (T : TerminalGroups V I) (A : Finset I) where
  branch : I → Set V
  contains : ∀ i, (T.terminals i : Set V) ⊆ branch i
  connected : ∀ i, (G.induce (branch i)).Connected
  disjoint : Pairwise fun i j => Disjoint (branch i) (branch j)
  adjacent : ∀ i ∈ A, ∀ j ∈ A, i ≠ j →
    ∃ x ∈ branch i, ∃ y ∈ branch j, G.Adj x y

/-- The paper's `(a,m)`-group-woven property. Its intended parameter
domain `1 ≤ a ≤ m` is imposed by the statements invoking this predicate.
The finite index type enumerates the nonempty parts of the partition. -/
def GroupWoven [DecidableEq V] (G : SimpleGraph V) (a m : ℕ) : Prop :=
  ∀ (I : Type) [Fintype I] [DecidableEq I] (T : TerminalGroups V I) (A : Finset I),
    A.card = a → T.terminalCount ≤ m → Nonempty (GroupRealisation G T A)

end HadwigerConstant.Graph
