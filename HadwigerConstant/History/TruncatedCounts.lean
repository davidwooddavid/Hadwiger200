import HadwigerConstant.History.CompleteResult
import HadwigerConstant.History.FamilyMonotonicity

/-!
# Appending the actual final truncated first round

The final district and minimum first system extend the saved first
family and add the final first snapshot. All old exceptions remain
in the new exceptional set. The three history ledgers keep the paper's
bounds with n+1 rounds, without requiring a mixed system in the final
round.
-/

set_option autoImplicit false
namespace HadwigerConstant.History
open Graph Paths Deletion Arithmetic.HistoryEstimates
open scoped Classical
universe u
variable {V : Type u} [Fintype V] {G : SimpleGraph V} {t a n : ℕ}
namespace Truncated
variable (H : Sequence G t a n) (I : InitialBatch G (H.state 0))
  (ha : 1 ≤ a) (B : FirstBatch G t (H.state (Fin.last n)))

noncomputable def lastPath (i : Fin a) : GraphPath G :=
  B.globalSystem.path (i.cast (H.state (Fin.last n)).ambient_tip_count.symm)
noncomputable def lastTail (i : Fin a) : GraphPath G := afterStart (lastPath H B i)

noncomputable def firstTail : (I.Index ⊕ (Fin n × Fin a)) ⊕ Fin a → GraphPath G
  | .inl i => H.allFirstTail I i
  | .inr i => lastTail H B i

noncomputable def snapshots : (Fin (n + 1) ⊕ Fin n) ⊕ Unit → Finset V
  | .inl i => H.snapshots i
  | .inr _ => B.minusFootprint

noncomputable def seed : Finset V := H.seed I ha ∪ B.district ∪ systemEnds B.globalSystem

noncomputable def excluded : Finset V :=
  smallSet G (seed H I ha B) (firstTail H I B) H.mixedTail (snapshots H B) t (1 / 1000)

noncomputable def retained : Finset V := B.minusFootprint \ excluded H I ha B

theorem old_footprint_subset : (H.state (Fin.last n)).footprint ⊆ B.minusFootprint :=
  Finset.subset_union_left

theorem oldFirst_inside_final (i : I.Index ⊕ (Fin n × Fin a)) :
    (H.allFirstTail I i).vertices ⊆ ((H.state (Fin.last n)).footprint : Set V) := by
  cases i with
  | inl i =>
    exact (afterStart_subset _ i.property).trans
      ((I.inside_footprint i.val).trans (H.state_monotone (Fin.le_last _)))
  | inr i =>
    exact (afterStart_subset _ (H.firstPath_length_pos i)).trans
      ((H.firstPath_inside_next i).trans (H.state_monotone (Fin.le_last _)))

theorem firstTail_disjoint : Pairwise (fun i j => Disjoint (firstTail H I B i).vertices (firstTail H I B j).vertices) := by
  have hcross : ∀ i j, Disjoint (H.allFirstTail I i).vertices (lastTail H B j).vertices := by
    intro i j
    apply Set.disjoint_left.mpr
    intro v hvi hvj
    have hvF := oldFirst_inside_final H I i hvi
    exact Set.disjoint_left.mp (afterStart_avoids (lastPath H B j) (B.length_pos _)
      ((H.state (Fin.last n)).footprint : Set V) (B.old_contact _)) hvj hvF
  intro i j hij
  cases i with
  | inl i =>
    cases j with
    | inl j => exact H.allFirstTail_disjoint I (fun he => hij (congrArg Sum.inl he))
    | inr j => exact hcross i j
  | inr i =>
    cases j with
    | inl j => exact (hcross j i).symm
    | inr j =>
      exact (B.globalSystem.disjoint (fun he => hij (congrArg Sum.inr (Fin.cast_injective _ he)))).mono
        (afterStart_subset _ (B.length_pos _)) (afterStart_subset _ (B.length_pos _))

theorem seed_card : ((seed H I ha B).card : ℝ) ≤
    (n + 1 : ℕ) * (t : ℝ) ^ (53 / 50 : ℝ) + (8 * (n + 1) + 3 : ℕ) * a := by
  have hOld := H.seed_card I ha
  have hJ := B.district_size
  have hE := systemEnds_card B.globalSystem
  have hEq : (systemEnds B.globalSystem).card ≤ 2 * a :=
    hE.trans_eq (congrArg (fun q => 2 * q) (H.state (Fin.last n)).ambient_tip_count)
  have hU1 := Finset.card_union_le (H.seed I ha) B.district
  have hU2 := Finset.card_union_le (H.seed I ha ∪ B.district) (systemEnds B.globalSystem)
  have hc : ((seed H I ha B).card : ℝ) ≤ (H.seed I ha).card + B.district.card + (systemEnds B.globalSystem).card := by
    exact_mod_cast (show (seed H I ha B).card ≤ (H.seed I ha).card + B.district.card + (systemEnds B.globalSystem).card by
      change (H.seed I ha ∪ B.district ∪ systemEnds B.globalSystem).card ≤ _
      omega)
  have hER : ((systemEnds B.globalSystem).card : ℝ) ≤ 2 * a := by exact_mod_cast hEq
  push_cast
  nlinarith [show (0 : ℝ) ≤ a from Nat.cast_nonneg _]

theorem saved_path_count :
    Fintype.card ((I.Index ⊕ (Fin n × Fin a)) ⊕ Fin a) + Fintype.card (Fin n × Fin (2 * a)) ≤
      (3 * (n + 1) + 1) * a := by
  have h := H.saved_path_count I
  simp only [Fintype.card_sum, Fintype.card_fin] at h ⊢
  nlinarith

theorem snapshot_count : Fintype.card ((Fin (n + 1) ⊕ Fin n) ⊕ Unit) ≤ 2 * (n + 1) + 1 := by
  simp only [Fintype.card_sum, Fintype.card_fin, Fintype.card_unit]
  omega

theorem old_excluded_subset : H.excluded I ha ⊆ excluded H I ha B :=
  smallSet_subset_of_embedding G (H.allFirstTail I) (firstTail H I B) H.mixedTail H.snapshots
    (snapshots H B) Sum.inl Sum.inl_injective (fun _ => rfl) Sum.inl (fun _ => rfl)
    (H.seed I ha) (seed H I ha B) (Finset.subset_union_left.trans Finset.subset_union_left) t (1 / 1000)

theorem seed_subset_excluded : seed H I ha B ⊆ excluded H I ha B := Finset.subset_union_left

theorem excluded_size (hNP : NorinPostleStatement.{u})
    (ht : Real.exp 740 ≤ (t : ℝ)) (hno : ¬ HasCliqueMinor G t)
    (hat : a ≤ t) (hn : (n + 1 : ℕ) ≤ (historyRounds (Real.log t) : ℝ)) :
    (1 + incidenceCoefficient t (1 / 1000)) * (excluded H I ha B).card ≤ (t : ℝ) ^ (6 / 5 : ℝ) := by
  have hatR : (a : ℝ) ≤ t := by exact_mod_cast hat
  have hR : 0 ≤ historyRounds (Real.log t) := (show (0 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) from Nat.cast_nonneg _).trans hn
  have hSeed := seed_card H I ha B
  have hSeedBound : ((seed H I ha B).card : ℝ) ≤
      historyRounds (Real.log t) * (t : ℝ) ^ (53 / 50 : ℝ) +
      (8 * historyRounds (Real.log t) + 3) * t := by
    apply hSeed.trans
    push_cast at hn ⊢
    gcongr
  have hP := saved_path_count H I
  have hPR : ((Fintype.card ((I.Index ⊕ (Fin n × Fin a)) ⊕ Fin a) + Fintype.card (Fin n × Fin (2 * a)) : ℕ) : ℝ) ≤
      (3 * (n + 1 : ℕ) + 1 : ℕ) * a := by exact_mod_cast hP
  have hPB : ((Fintype.card ((I.Index ⊕ (Fin n × Fin a)) ⊕ Fin a) + Fintype.card (Fin n × Fin (2 * a)) : ℕ) : ℝ) ≤
      (3 * historyRounds (Real.log t) + 1) * t := by
    apply hPR.trans
    push_cast at hn ⊢
    gcongr
  have hS := snapshot_count (n := n)
  have hSR : (Fintype.card ((Fin (n + 1) ⊕ Fin n) ⊕ Unit) : ℝ) ≤ 2 * (n + 1 : ℕ) + 1 := by exact_mod_cast hS
  have hSB : (Fintype.card ((Fin (n + 1) ⊕ Fin n) ⊕ Unit) : ℝ) ≤ 2 * historyRounds (Real.log t) + 1 := by
    push_cast at hSR hn
    linarith
  exact smallSet_small G hNP (seed H I ha B) (firstTail H I B) H.mixedTail
    (firstTail_disjoint H I B) H.mixedTail_disjoint (snapshots H B) t ht hno hSeedBound hPB hSB

assert_no_sorry old_footprint_subset
assert_no_sorry oldFirst_inside_final
assert_no_sorry firstTail_disjoint
assert_no_sorry seed_card
assert_no_sorry saved_path_count
assert_no_sorry snapshot_count
assert_no_sorry old_excluded_subset
assert_no_sorry seed_subset_excluded
assert_no_sorry excluded_size
#print axioms excluded_size
end Truncated
end HadwigerConstant.History
