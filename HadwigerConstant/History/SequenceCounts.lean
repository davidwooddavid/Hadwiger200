import HadwigerConstant.History.InitialBatch
import HadwigerConstant.History.SnapshotCounts

/-!
# The actual saved-path, snapshot and small-set ledgers

The sets in the history count are explicit unions of districts, tips,
actual path ends and the actual weighted deleted sets. Their bounds
are derived from the finite round data. The optional initial system is
included with its zero-length paths omitted from the contraction family.
-/

set_option autoImplicit false
namespace HadwigerConstant.History
open Graph Paths
open scoped Classical
universe u
variable {V : Type u} [Fintype V] {G : SimpleGraph V} {t a n : ℕ}

omit [Fintype V] in
theorem biUnion_card_real_le {I : Type*} [Fintype I] (f : I → Finset V) (c : ℝ)
    (hc : ∀ i, ((f i).card : ℝ) ≤ c) :
    (((Finset.univ.biUnion f).card : ℕ) : ℝ) ≤ Fintype.card I * c := by
  classical
  have h : (((Finset.univ.biUnion f).card : ℕ) : ℝ) ≤ ∑ i : I, ((f i).card : ℝ) := by
    exact_mod_cast (Finset.card_biUnion_le : (Finset.univ.biUnion f).card ≤ ∑ i : I, (f i).card)
  have hs := Finset.sum_le_sum (fun i (_ : i ∈ (Finset.univ : Finset I)) => hc i)
  exact h.trans (by simpa only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] using hs)

namespace Sequence
variable (H : Sequence G t a n) (I : InitialBatch G (H.state 0))

noncomputable def allFirstTail : I.Index ⊕ (Fin n × Fin a) → GraphPath G
  | .inl i => I.tail i
  | .inr i => H.firstTail i

theorem allFirstTail_disjoint : Pairwise (fun i j =>
    Disjoint (H.allFirstTail I i).vertices (H.allFirstTail I j).vertices) := by
  intro i j hne
  cases i with
  | inl i =>
    cases j with
    | inl j => exact I.tail_disjoint (fun he => hne (congrArg Sum.inl he))
    | inr j =>
      apply Set.disjoint_left.mpr
      intro v hvi hvj
      have hvF : v ∈ (H.state j.1.castSucc).footprint :=
        H.state_monotone (Fin.zero_le _) (I.inside_footprint i.val
          (afterStart_subset _ i.property hvi))
      exact Set.disjoint_left.mp
        (afterStart_avoids (H.firstPath j) (H.firstPath_length_pos j)
          ((H.state j.1.castSucc).footprint : Set V) ((H.first j.1).old_contact _)) hvj hvF
  | inr i =>
    cases j with
    | inl j =>
      apply Disjoint.symm
      apply Set.disjoint_left.mpr
      intro v hvj hvi
      have hvF : v ∈ (H.state i.1.castSucc).footprint :=
        H.state_monotone (Fin.zero_le _) (I.inside_footprint j.val
          (afterStart_subset _ j.property hvj))
      exact Set.disjoint_left.mp
        (afterStart_avoids (H.firstPath i) (H.firstPath_length_pos i)
          ((H.state i.1.castSucc).footprint : Set V) ((H.first i.1).old_contact _)) hvi hvF
    | inr j => exact H.firstTail_disjoint (fun he => hne (congrArg Sum.inr he))

noncomputable def districts : Finset V := Finset.univ.biUnion (fun i : Fin n => (H.first i).district)
noncomputable def tips : Finset V := Finset.univ.biUnion (fun i : Fin (n + 1) => (H.state i).tips)
noncomputable def ends : Finset V := systemEnds I.globalSystem ∪ Finset.univ.biUnion
  (fun i : Fin n => systemEnds (H.first i).globalSystem ∪ systemEnds (H.mixed i).globalSystem)
noncomputable def deleted (ha : 1 ≤ a) : Finset V :=
  Finset.univ.biUnion (fun i : Fin n => (H.mixed i).globalDeleted ha)
noncomputable def seed (ha : 1 ≤ a) : Finset V := H.districts ∪ H.tips ∪ H.ends I ∪ H.deleted ha

noncomputable def snapshots : Fin (n + 1) ⊕ Fin n → Finset V
  | .inl i => (H.state i).footprint
  | .inr i => (H.first i).minusFootprint

theorem saved_path_count :
    Fintype.card (I.Index ⊕ (Fin n × Fin a)) + Fintype.card (Fin n × Fin (2 * a)) ≤ (3 * n + 1) * a := by
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
  have h := I.tail_count
  nlinarith

theorem snapshot_count : Fintype.card (Fin (n + 1) ⊕ Fin n) = 2 * n + 1 := by
  simp only [Fintype.card_sum, Fintype.card_fin]
  omega

theorem seed_card (ha : 1 ≤ a) : (H.seed I ha).card ≤
    n * (t : ℝ) ^ (53 / 50 : ℝ) + (8 * n + 3) * a := by
  have hD := biUnion_card_real_le (fun i : Fin n => (H.first i).district)
    ((t : ℝ) ^ (53 / 50 : ℝ)) (fun i => (H.first i).district_size)
  have hT := biUnion_card_real_le (fun i : Fin (n + 1) => (H.state i).tips)
    (a : ℝ) (fun i => by rw [(H.state i).tips_card])
  have hEround : ∀ i : Fin n,
      (systemEnds (H.first i).globalSystem ∪ systemEnds (H.mixed i).globalSystem).card ≤ 6 * a := by
    intro i
    have h1 := systemEnds_card (H.first i).globalSystem
    have h1a : (systemEnds (H.first i).globalSystem).card ≤ 2 * a :=
      h1.trans_eq (congrArg (fun q => 2 * q) (H.state i.castSucc).ambient_tip_count)
    have h2 := systemEnds_card (H.mixed i).globalSystem
    have h2a : (systemEnds (H.mixed i).globalSystem).card ≤ 2 * (2 * a) :=
      h2.trans_eq (congrArg (fun q => 2 * q) (MixedBatch.path_count (S := H.state i.castSucc)))
    have h3 := Finset.card_union_le (systemEnds (H.first i).globalSystem) (systemEnds (H.mixed i).globalSystem)
    omega
  have hE := biUnion_card_real_le (fun i : Fin n =>
    systemEnds (H.first i).globalSystem ∪ systemEnds (H.mixed i).globalSystem)
    (6 * (a : ℝ)) (fun i => by exact_mod_cast hEround i)
  have hE0 : ((systemEnds I.globalSystem).card : ℝ) ≤ 2 * a := by
    have h := systemEnds_card I.globalSystem
    have hq := I.path_count
    exact_mod_cast (show (systemEnds I.globalSystem).card ≤ 2 * a by omega)
  have hC := biUnion_card_real_le (fun i : Fin n => (H.mixed i).globalDeleted ha)
    (a : ℝ) (fun i => by exact_mod_cast (H.mixed i).globalDeleted_card ha)
  have heNat := Finset.card_union_le (systemEnds I.globalSystem) (Finset.univ.biUnion
    (fun i : Fin n => systemEnds (H.first i).globalSystem ∪ systemEnds (H.mixed i).globalSystem))
  have heR : ((H.ends I).card : ℝ) ≤ (systemEnds I.globalSystem).card +
      (Finset.univ.biUnion (fun i : Fin n => systemEnds (H.first i).globalSystem ∪
        systemEnds (H.mixed i).globalSystem)).card := by exact_mod_cast heNat
  have hu1 := Finset.card_union_le H.districts H.tips
  have hu2 := Finset.card_union_le (H.districts ∪ H.tips) (H.ends I)
  have hu3 := Finset.card_union_le (H.districts ∪ H.tips ∪ H.ends I) (H.deleted ha)
  have hu : ((H.seed I ha).card : ℝ) ≤ H.districts.card + H.tips.card + (H.ends I).card + (H.deleted ha).card := by
    exact_mod_cast (show (H.seed I ha).card ≤ H.districts.card + H.tips.card + (H.ends I).card + (H.deleted ha).card by
      change (H.districts ∪ H.tips ∪ H.ends I ∪ H.deleted ha).card ≤ _
      omega)
  simp only [Fintype.card_fin, Nat.cast_add, Nat.cast_one] at hD hT hE hC
  change ((H.districts).card : ℝ) ≤ _ at hD
  change ((H.tips).card : ℝ) ≤ _ at hT
  change ((H.deleted ha).card : ℝ) ≤ _ at hC
  nlinarith

assert_no_sorry allFirstTail_disjoint
assert_no_sorry saved_path_count
assert_no_sorry snapshot_count
assert_no_sorry seed_card
#print axioms seed_card
end Sequence
end HadwigerConstant.History
