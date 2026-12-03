import HadwigerConstant.History.SequenceSmallSet
import HadwigerConstant.History.SequencePhases

/-!
# Assigning retained vertices to their original phase paths

The owner of a mixed path's zero-cost vertex is an earlier phase.
Only a mixed path's new positive-cost vertices are assigned to that
mixed batch. Saved path ends are in the excluded seed, so every retained
vertex lies on the corresponding actual shortened path.
-/

set_option autoImplicit false
namespace HadwigerConstant.History
open Graph Paths
open scoped Classical
universe u
variable {V : Type u} [Fintype V] {G : SimpleGraph V} {t a n : ℕ}
namespace Sequence
variable (H : Sequence G t a n) (I : InitialBatch G (H.state 0)) (ha : 1 ≤ a)

def firstTime : I.Index ⊕ (Fin n × Fin a) → ℕ
  | .inl _ => 0
  | .inr i => 2 * i.1.val + 1

def mixedTime (i : Fin n × Fin (2 * a)) : ℕ := 2 * i.1.val + 2

theorem retained_not_seed (v : V) (hv : v ∈ H.retained I ha) : v ∉ H.seed I ha :=
  fun h => (Finset.mem_sdiff.mp hv).2 (H.seed_subset_excluded I ha h)

omit [Fintype V] in
theorem system_start_in_ends {A B : Set V} {q : ℕ} (Q : PathSystem G A B q) (i : Fin q) :
    (Q.path i).start ∈ systemEnds Q :=
  Finset.mem_union_left _ (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩)

theorem retained_system_owner (v : V) (hv : v ∈ H.retained I ha) :
    (firstEntry H.timeline v = 0 ∧ v ∈ I.globalSystem.vertices) ∨
    (∃ i : Fin n, firstEntry H.timeline v = 2 * i.val + 1 ∧ v ∈ (H.first i).globalSystem.vertices) ∨
    (∃ i : Fin n, firstEntry H.timeline v = 2 * i.val + 2 ∧
      v ∈ (H.mixed i).globalSystem.vertices ∧ v ∉ (H.first i).zeroCost) := by
  let k := firstEntry H.timeline v
  have hfinal := (Finset.mem_sdiff.mp hv).1
  have hnot := H.retained_not_seed I ha v hv
  have hk : k ≤ 2 * n := H.firstEntry_bound v hfinal
  have hm : v ∈ H.timeline k := firstEntry_mem H.timeline v ⟨2 * n, by rwa [H.timeline_final]⟩
  by_cases hk0 : k = 0
  · left
    refine ⟨hk0, ?_⟩
    rw [hk0, H.timeline_zero, I.footprint_eq] at hm
    rcases Finset.mem_union.mp hm with hf | hp
    · exact (hnot (H.tips_in_seed I ha 0 (I.fixed_subset hf))).elim
    · exact (MinCost.mem_systemVertices _ v).mp hp
  · right
    have hprev : v ∉ H.timeline (k - 1) := firstEntry_not_mem H.timeline v _ (by omega)
    by_cases hodd : k % 2 = 1
    · left
      let i : Fin n := ⟨k / 2, by omega⟩
      have he : k = 2 * i.val + 1 := by dsimp [i]; omega
      have hep : k - 1 = 2 * i.castSucc.val := by dsimp [i]; omega
      refine ⟨i, he, ?_⟩
      rw [he, H.timeline_odd i] at hm
      rw [hep, H.timeline_even i.castSucc] at hprev
      rcases Finset.mem_union.mp hm with hF | hK
      · exact (hprev hF).elim
      · rcases Finset.mem_union.mp hK with hJ | hP
        · exact (hnot (H.district_in_seed I ha i hJ)).elim
        · exact (MinCost.mem_systemVertices _ v).mp hP
    · right
      let i : Fin n := ⟨k / 2 - 1, by omega⟩
      have he : k = 2 * i.succ.val := by dsimp [i]; omega
      have hep : k - 1 = 2 * i.val + 1 := by dsimp [i]; omega
      refine ⟨i, by dsimp [k] at he ⊢; omega, ?_, ?_⟩
      · rw [he, H.timeline_even i.succ, H.next i] at hm
        rw [hep, H.timeline_odd i] at hprev
        rcases Finset.mem_union.mp hm with ho | hn
        · exact (hprev ho).elim
        · exact (MinCost.mem_systemVertices _ v).mp hn
      · intro hK
        apply hprev
        rw [hep, H.timeline_odd i]
        exact Finset.mem_union_right _ hK

theorem retained_path_owner (v : V) (hv : v ∈ H.retained I ha) :
    (∃ i : I.Index ⊕ (Fin n × Fin a),
      v ∈ (H.allFirstTail I i).vertices ∧ H.firstTime I i = firstEntry H.timeline v) ∨
    (∃ i : Fin n × Fin (2 * a), v ∈ (H.mixedTail i).vertices ∧
      v ∉ (H.first i.1).zeroCost ∧ mixedTime i = firstEntry H.timeline v) := by
  have hnot := H.retained_not_seed I ha v hv
  rcases H.retained_system_owner I ha v hv with ⟨hk, hp⟩ | ⟨i, hk, hp⟩ | ⟨i, hk, hp, hK⟩
  · obtain ⟨j, hj⟩ := hp
    have hne : v ≠ (I.globalSystem.path j).start := by
      intro he
      apply hnot
      rw [he]
      exact H.initialEnds_in_seed I ha (system_start_in_ends I.globalSystem j)
    have hpos : 0 < (I.globalSystem.path j).length :=
      lt_of_le_of_lt (Nat.zero_le _) ((I.globalSystem.path j).length_dropUntil_lt v hj hne)
    left
    refine ⟨.inl ⟨j, hpos⟩, ?_, hk.symm⟩
    change v ∈ (afterStart (I.globalSystem.path j)).vertices
    rw [afterStart_vertices _ hpos]
    exact ⟨hj, hne⟩
  · obtain ⟨j, hj⟩ := hp
    let p : Fin a := j.cast (H.state i.castSucc).ambient_tip_count
    have hepath : H.firstPath (i, p) = (H.first i).globalSystem.path j := rfl
    have hne : v ≠ ((H.first i).globalSystem.path j).start := by
      intro he
      apply hnot
      rw [he]
      exact H.firstEnds_in_seed I ha i (system_start_in_ends (H.first i).globalSystem j)
    left
    refine ⟨.inr (i, p), ?_, hk.symm⟩
    change v ∈ (afterStart (H.firstPath (i, p))).vertices
    rw [afterStart_vertices _ (H.firstPath_length_pos (i, p)), hepath]
    exact ⟨hj, hne⟩
  · obtain ⟨j, hj⟩ := hp
    let p : Fin (2 * a) := j.cast (MixedBatch.path_count (S := H.state i.castSucc))
    have hepath : H.mixedPath (i, p) = (H.mixed i).globalSystem.path j := rfl
    have hne : v ≠ ((H.mixed i).globalSystem.path j).start := by
      intro he
      apply hnot
      rw [he]
      exact H.mixedEnds_in_seed I ha i (system_start_in_ends (H.mixed i).globalSystem j)
    right
    refine ⟨(i, p), ?_, hK, hk.symm⟩
    change v ∈ (afterStart (H.mixedPath (i, p))).vertices
    rw [afterStart_vertices _ (H.mixedPath_length_pos (i, p)), hepath]
    exact ⟨hj, hne⟩

assert_no_sorry retained_not_seed
assert_no_sorry system_start_in_ends
assert_no_sorry retained_system_owner
assert_no_sorry retained_path_owner
#print axioms retained_path_owner
end Sequence
end HadwigerConstant.History
