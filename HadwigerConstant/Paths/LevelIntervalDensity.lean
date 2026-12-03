import HadwigerConstant.Paths.IntervalDensity
import Mathlib.Util.AssertNoSorry

/-!
# The interval edge charge from conservation-level bounds

For weighted residual augmentations the flow cut identity bounds the
number of intervals crossing each strict level directly. These bounds
give the same equal-left-endpoint edge charge as the paper's assignment
of positive vertex arcs to individual augmenting paths.
-/

set_option autoImplicit false

namespace HadwigerConstant.Graph

open Paths
open scoped Classical

universe u
variable {V : Type u} [Fintype V] (G : SimpleGraph V)

/-- A level-cut formulation of precisely the same interval charging bound. -/
theorem edge_count_of_level_bounds (left right : V → ℝ) (q : ℕ)
    (hlen : ∀ v, left v + 1 ≤ right v)
    (hcross : ∀ r : ℝ, (Finset.univ.filter (fun v => left v < r ∧ r ≤ right v)).card ≤ q)
    (hadj : ∀ v w, G.Adj v w → left v ≤ right w ∧ left w ≤ right v) :
    2 * edgeCount G ≤ (3 * q - 1) * Fintype.card V := by
  apply edge_count_of_ordered_bounds G left q
  · intro v
    apply (Finset.card_le_card (t := Finset.univ.filter (fun w => left w < left v ∧ left v ≤ right w)) ?_).trans
      (hcross (left v))
    intro w hw
    obtain ⟨_, hvw, hlt⟩ := Finset.mem_filter.mp hw
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt, (hadj v w hvw).1⟩
  · intro v
    have hv : v ∉ equalNeighbors G left v := by simp [equalNeighbors]
    have hsub : insert v (equalNeighbors G left v) ⊆
        Finset.univ.filter (fun w => left w < left v + 1 ∧ left v + 1 ≤ right w) := by
      intro w hw
      have heq : left w = left v := by
        rcases Finset.mem_insert.mp hw with rfl | hw
        · rfl
        · exact (Finset.mem_filter.mp hw).2.2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by linarith, by simpa [heq] using hlen w⟩
    have h := (Finset.card_le_card hsub).trans (hcross (left v + 1))
    simpa [Finset.card_insert_of_notMem hv] using h

assert_no_sorry edge_count_of_level_bounds
#print axioms edge_count_of_level_bounds

end HadwigerConstant.Graph
