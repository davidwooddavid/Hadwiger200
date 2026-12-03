import HadwigerConstant.Combinatorics.TerminalCounts
import Mathlib.Order.Partition.Finpartition

/-!
# Junction counts for actual finite partitions

This adapter applies equation `root:junctioncount` in Lemma 10.5 to a mathlib
`Finpartition`. Part sizes, the terminal count and the number of parts are
computed from the actual partition, rather than supplied independently.
-/

set_option autoImplicit false

namespace HadwigerConstant
namespace TerminalPartition

variable {V : Type*} [DecidableEq V] {S : Finset V} (P : Finpartition S)

/-- Equation `root:junctioncount`: the size function on actual parts. -/
def partSize (i : P.parts) : ℕ := i.val.card

lemma partSize_pos (i : P.parts) : 1 ≤ partSize P i := by
  exact Finset.card_pos.mpr (P.nonempty_of_mem_parts i.property)

lemma terminalCount_eq : terminalCount (partSize P) = S.card := by
  simpa [terminalCount, partSize, Finset.sum_attach] using P.sum_card_parts

/-- Equation `root:junctioncount` for a partition with designated parts.
`g₁` counts exactly those singleton parts that are not designated. -/
theorem junction_bounds (D : Finset P.parts)
    (hsize : ∀ i : P.parts, i.val.card ≤ 4) :
    let g₁ := (undesignatedSingletons (partSize P) D).card
    S.card + D.card ≤ 2 * junctionBudget S.card D.card P.parts.card g₁ ∧
      junctionBudget S.card D.card P.parts.card g₁ ≤ (3 * S.card + 3) / 4 + D.card := by
  have h := terminal_partition_junction_bounds (partSize P) D (partSize_pos P) hsize
  simpa only [terminalCount_eq, Fintype.card_coe] using h

end TerminalPartition
end HadwigerConstant
