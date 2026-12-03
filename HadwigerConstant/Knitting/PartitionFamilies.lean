import HadwigerConstant.Knitting.Families
import Mathlib.Util.AssertNoSorry

/-!
# Original terminal partitions as indexed forest groups

The partial forests use the actual parts as owner labels. These adapters
preserve nonemptiness, disjointness, exact terminal union, admissibility
and total terminal count for the failed partition in Section4.
-/

set_option autoImplicit false

namespace HadwigerConstant.Knitting

open scoped Classical

universe u
variable {V : Type u} [DecidableEq V] {R : Finset V}

def partitionGroups (P : Finpartition R) : P.parts → Finset V := Subtype.val

theorem partitionGroups_nonempty (P : Finpartition R) : ∀ i, (partitionGroups P i).Nonempty :=
  fun i => P.nonempty_of_mem_parts i.property

theorem partitionGroups_disjoint (P : Finpartition R) :
    Pairwise (fun i j => Disjoint (partitionGroups P i) (partitionGroups P j)) := by
  intro i j hij
  exact P.disjoint i.property j.property (fun h => hij (Subtype.ext h))

theorem partitionGroups_admissible (P : Finpartition R) {a s : ℕ} (hP : Admissible P a s) :
    AdmissibleFamily (partitionGroups P) a s := by
  constructor
  · intro i
    exact hP.1 i.val i.property
  · change (Finset.univ.filter (fun i : P.parts => 2 ≤ i.val.card)).card ≤ a
    rw [Finset.univ_eq_attach]
    rw [Finset.filter_attach (fun p : Finset V => 2 ≤ p.card) P.parts]
    simpa using hP.2

theorem partitionGroups_count (P : Finpartition R) :
    (∑ i, (partitionGroups P i).card) = R.card := by
  simpa only [partitionGroups, Finset.sum_coe_sort] using P.sum_card_parts

theorem partitionGroups_union (P : Finpartition R) :
    Finset.univ.biUnion (partitionGroups P) = R := by
  ext r
  constructor
  · intro hr
    obtain ⟨i, _, hri⟩ := Finset.mem_biUnion.mp hr
    exact P.subset i.property hri
  · intro hr
    obtain ⟨p, hp, _⟩ := P.existsUnique_mem hr
    exact Finset.mem_biUnion.mpr ⟨⟨p, hp.1⟩, Finset.mem_univ _, hp.2⟩

theorem partitionGroups_realises (G : SimpleGraph V) (P : Finpartition R) :
    Nonempty (TerminalRealisation G (partitionGroups P)) ↔ Realises G P := Iff.rfl

assert_no_sorry partitionGroups_count
assert_no_sorry partitionGroups_union

end HadwigerConstant.Knitting
