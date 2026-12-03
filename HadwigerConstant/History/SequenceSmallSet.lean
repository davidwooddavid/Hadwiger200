import HadwigerConstant.History.SequenceCounts
import HadwigerConstant.History.Timeline

/-!
# The actual small exceptional set of a complete history

The explicit round ledgers supply every premise of hist:size. The
exceptional set includes every chronological snapshot, including the
final footprint. The result here is the small-set estimate, rather
than the full history colouring conclusion.
-/

set_option autoImplicit false
namespace HadwigerConstant.History
open Graph Paths Deletion Arithmetic.HistoryEstimates
open scoped Classical
universe u
variable {V : Type u} [Fintype V] {G : SimpleGraph V} {t a n : ℕ}
namespace Sequence
variable (H : Sequence G t a n) (I : InitialBatch G (H.state 0)) (ha : 1 ≤ a)

noncomputable def excluded : Finset V :=
  smallSet G (H.seed I ha) (H.allFirstTail I) H.mixedTail H.snapshots t (1 / 1000)

noncomputable def retained : Finset V := (H.state (Fin.last n)).footprint \ H.excluded I ha

theorem seed_subset_excluded : H.seed I ha ⊆ H.excluded I ha := Finset.subset_union_left

theorem timeline_snapshot (k : ℕ) : ∃ j : Fin (n + 1) ⊕ Fin n, H.timeline k = H.snapshots j := by
  unfold timeline
  split_ifs with hq heven
  · exact ⟨.inl (Fin.castSucc ⟨k / 2, hq⟩), rfl⟩
  · exact ⟨.inr ⟨k / 2, hq⟩, rfl⟩
  · exact ⟨.inl (Fin.last n), rfl⟩

theorem first_nonexceptional (v : V) (hv : v ∉ H.excluded I ha) (k : ℕ) :
    v ∉ exceptional G (H.allFirstTail I) (H.timeline k) t (1 / 1000) := by
  obtain ⟨j, hj⟩ := H.timeline_snapshot k
  rw [hj]
  intro he
  apply hv
  exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr
    ⟨j, Finset.mem_univ _, Finset.mem_union_left _ he⟩)

theorem mixed_nonexceptional (v : V) (hv : v ∉ H.excluded I ha) (k : ℕ) :
    v ∉ exceptional G H.mixedTail (H.timeline k) t (1 / 1000) := by
  obtain ⟨j, hj⟩ := H.timeline_snapshot k
  rw [hj]
  intro he
  apply hv
  exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr
    ⟨j, Finset.mem_univ _, Finset.mem_union_right _ he⟩)

theorem excluded_size (hNP : NorinPostleStatement.{u})
    (ht : Real.exp 740 ≤ (t : ℝ)) (hno : ¬ HasCliqueMinor G t)
    (hat : a ≤ t) (hn : (n : ℝ) ≤ historyRounds (Real.log t)) :
    (1 + incidenceCoefficient t (1 / 1000)) * (H.excluded I ha).card ≤
      (t : ℝ) ^ (6 / 5 : ℝ) := by
  have hatR : (a : ℝ) ≤ t := by exact_mod_cast hat
  have hRnonneg : 0 ≤ historyRounds (Real.log t) := (Nat.cast_nonneg n).trans hn
  have hseed := H.seed_card I ha
  have hseedBound : ((H.seed I ha).card : ℝ) ≤
      historyRounds (Real.log t) * (t : ℝ) ^ (53 / 50 : ℝ) +
      (8 * historyRounds (Real.log t) + 3) * t := by
    calc
      ((H.seed I ha).card : ℝ) ≤ n * (t : ℝ) ^ (53 / 50 : ℝ) + (8 * n + 3) * a := hseed
      _ ≤ _ := by gcongr
  have hp := H.saved_path_count I
  have hpR : ((Fintype.card (I.Index ⊕ (Fin n × Fin a)) +
      Fintype.card (Fin n × Fin (2 * a)) : ℕ) : ℝ) ≤ (3 * (n : ℝ) + 1) * a := by exact_mod_cast hp
  have hpBound : ((Fintype.card (I.Index ⊕ (Fin n × Fin a)) +
      Fintype.card (Fin n × Fin (2 * a)) : ℕ) : ℝ) ≤
      (3 * historyRounds (Real.log t) + 1) * t := by
    exact hpR.trans (by gcongr)
  have hsBound : (Fintype.card (Fin (n + 1) ⊕ Fin n) : ℝ) ≤ 2 * historyRounds (Real.log t) + 1 := by
    rw [snapshot_count (n := n)]
    push_cast
    linarith
  exact smallSet_small G hNP (H.seed I ha) (H.allFirstTail I) H.mixedTail
    (H.allFirstTail_disjoint I) H.mixedTail_disjoint H.snapshots t ht hno hseedBound hpBound hsBound

assert_no_sorry seed_subset_excluded
assert_no_sorry timeline_snapshot
assert_no_sorry first_nonexceptional
assert_no_sorry mixed_nonexceptional
assert_no_sorry excluded_size
#print axioms excluded_size
end Sequence
end HadwigerConstant.History
