import HadwigerConstant.History.SequenceOwnership

/-!
# The actual path contributions at a snapshot

A first path contributes its retained tail after its first snapshot.
A mixed path contributes only retained vertices outside its saved
zero-cost set after its mixed snapshot. These explicit contributions
supply the pathwise neighbour bounds used for edge charging.
-/

set_option autoImplicit false
namespace HadwigerConstant.History
open Graph Paths
open scoped Classical
universe u
variable {V : Type u} [Fintype V] {G : SimpleGraph V} {t a n : ℕ}
namespace Sequence
variable (H : Sequence G t a n) (I : InitialBatch G (H.state 0)) (ha : 1 ≤ a)

noncomputable def firstPart (k : ℕ) (i : I.Index ⊕ (Fin n × Fin a)) : Finset V :=
  if H.firstTime I i ≤ k then (H.retained I ha).filter (fun w => w ∈ (H.allFirstTail I i).vertices) else ∅

noncomputable def mixedPart (k : ℕ) (i : Fin n × Fin (2 * a)) : Finset V :=
  if mixedTime i ≤ k then (H.retained I ha).filter
    (fun w => w ∈ (H.mixedTail i).vertices ∧ w ∉ (H.first i.1).zeroCost) else ∅

theorem firstPath_inside_minus (i : Fin n × Fin a) :
    (H.firstPath i).vertices ⊆ ((H.first i.1).minusFootprint : Set V) := by
  intro v hv
  exact Finset.mem_union_right _ (Finset.mem_union_right _ ((MinCost.mem_systemVertices _ v).mpr ⟨_, hv⟩))

theorem firstTail_inside_time (i : I.Index ⊕ (Fin n × Fin a)) :
    (H.allFirstTail I i).vertices ⊆ (H.timeline (H.firstTime I i) : Set V) := by
  cases i with
  | inl i =>
    rw [firstTime, H.timeline_zero]
    exact (afterStart_subset _ i.property).trans (I.inside_footprint i.val)
  | inr i =>
    rw [firstTime, H.timeline_odd i.1]
    exact (afterStart_subset _ (H.firstPath_length_pos i)).trans (H.firstPath_inside_minus i)

theorem mixedTail_inside_time (i : Fin n × Fin (2 * a)) :
    (H.mixedTail i).vertices ⊆ (H.timeline (mixedTime i) : Set V) := by
  have he : mixedTime i = 2 * i.1.succ.val := by dsimp [mixedTime]; omega
  rw [he, H.timeline_even i.1.succ]
  exact (afterStart_subset _ (H.mixedPath_length_pos i)).trans (H.mixedPath_inside_next i)

theorem firstPart_subset (k : ℕ) (i : I.Index ⊕ (Fin n × Fin a)) :
    (H.firstPart I ha k i : Set V) ⊆ (H.allFirstTail I i).vertices := by
  intro w hw
  unfold firstPart at hw
  split_ifs at hw with hi
  · exact (Finset.mem_filter.mp hw).2
  · exact (Finset.notMem_empty w hw).elim

theorem mixedPart_subset (k : ℕ) (i : Fin n × Fin (2 * a)) :
    (H.mixedPart I ha k i : Set V) ⊆ (H.mixedTail i).vertices := by
  intro w hw
  unfold mixedPart at hw
  split_ifs at hw with hi
  · exact (Finset.mem_filter.mp hw).2.1
  · exact (Finset.notMem_empty w hw).elim

theorem firstPart_contained (k : ℕ) (i : I.Index ⊕ (Fin n × Fin a))
    (hi : (H.firstPart I ha k i).Nonempty) :
    (H.allFirstTail I i).vertices ⊆ (H.timeline k : Set V) := by
  have htime : H.firstTime I i ≤ k := by
    by_contra hn
    simp only [firstPart, if_neg hn, Finset.not_nonempty_empty] at hi
  exact (H.firstTail_inside_time I i).trans (H.timeline_monotone htime)

theorem mixedPart_contained (k : ℕ) (i : Fin n × Fin (2 * a))
    (hi : (H.mixedPart I ha k i).Nonempty) :
    (H.mixedTail i).vertices ⊆ (H.timeline k : Set V) := by
  have htime : mixedTime i ≤ k := by
    by_contra hn
    simp only [mixedPart, if_neg hn, Finset.not_nonempty_empty] at hi
  exact (H.mixedTail_inside_time i).trans (H.timeline_monotone htime)

theorem firstPart_bound (k : ℕ) (v : V) (hv : v ∉ H.timeline k)
    (i : I.Index ⊕ (Fin n × Fin a)) :
    ((H.firstPart I ha k i).filter (G.Adj v)).card ≤ 3 := by
  by_cases hi : H.firstTime I i ≤ k
  · cases i with
    | inl i =>
      have hvF : v ∉ (H.state 0).footprint := by
        intro h
        apply hv
        apply H.timeline_monotone (Nat.zero_le k)
        rwa [H.timeline_zero]
      have hbound := I.exterior_neighbours v hvF i.val
      have hsub : (H.firstPart I ha k (.inl i)).filter (G.Adj v) ⊆
          (I.globalSystem.path i.val).neighborsOn v := by
        intro w hw
        obtain ⟨hwP, hwAdj⟩ := Finset.mem_filter.mp hw
        exact (neighborsOn_mem G _ _ _).mpr
          ⟨afterStart_subset _ i.property (H.firstPart_subset I ha k (.inl i) hwP), hwAdj⟩
      exact (Finset.card_le_card hsub).trans hbound
    | inr i =>
      have hvF : v ∉ (H.first i.1).minusFootprint := by
        intro h
        apply hv
        apply H.timeline_monotone hi
        change v ∈ H.timeline (2 * i.1.val + 1)
        rwa [H.timeline_odd i.1]
      have hvA : v ∈ ambient (H.state i.1.castSucc).footprint (H.state i.1.castSucc).tips := by
        intro h
        exact hvF (Finset.mem_union_left _ (Finset.mem_sdiff.mp h).1)
      have hvP : v ∉ (H.first i.1).globalSystem.vertices := by
        intro h
        exact hvF (Finset.mem_union_right _ (Finset.mem_union_right _ ((MinCost.mem_systemVertices _ v).mpr h)))
      have hbound := (H.first i.1).exterior_neighbours v hvA hvP
        (i.2.cast (H.state i.1.castSucc).ambient_tip_count.symm)
      have hsub : (H.firstPart I ha k (.inr i)).filter (G.Adj v) ⊆
          (H.firstPath i).neighborsOn v := by
        intro w hw
        obtain ⟨hwP, hwAdj⟩ := Finset.mem_filter.mp hw
        exact (neighborsOn_mem G _ _ _).mpr
          ⟨afterStart_subset _ (H.firstPath_length_pos i) (H.firstPart_subset I ha k (.inr i) hwP), hwAdj⟩
      exact (Finset.card_le_card hsub).trans hbound
  · simp only [firstPart, if_neg hi, Finset.filter_empty, Finset.card_empty, Nat.zero_le]

theorem mixedPart_bound (k : ℕ) (v : V) (hv : v ∉ H.timeline k)
    (i : Fin n × Fin (2 * a)) :
    ((H.mixedPart I ha k i).filter (G.Adj v)).card ≤ 3 := by
  by_cases hi : mixedTime i ≤ k
  · have hvF : v ∉ (H.mixed i.1).plusFootprint := by
      intro h
      apply hv
      apply H.timeline_monotone hi
      have he : mixedTime i = 2 * i.1.succ.val := by dsimp [mixedTime]; omega
      rw [he, H.timeline_even i.1.succ, H.next i.1]
      exact h
    have hD : ∀ w ∈ H.mixedPart I ha k i,
        w ∈ (H.mixed i.1).globalSystem.vertices ∧ w ∉ (H.first i.1).zeroCost ∧
        w ∉ (H.mixed i.1).region ∧ w ∉ (H.mixed i.1).globalDeleted ha := by
      intro w hw
      have hwF := hw
      simp only [mixedPart, if_pos hi, Finset.mem_filter] at hwF
      have hwP : w ∈ (H.mixed i.1).globalSystem.vertices :=
        ⟨_, afterStart_subset _ (H.mixedPath_length_pos i) hwF.2.1⟩
      have hn := H.retained_not_seed I ha w hwF.1
      refine ⟨hwP, hwF.2.2, ?_, fun he => hn (H.deleted_in_seed I ha i.1 he)⟩
      intro hwC
      have htip : w ∈ (H.mixed i.1).globalTips := by
        change w ∈ ((H.mixed i.1).globalTips : Set V)
        rw [← (H.mixed i.1).region_meets_system]
        exact ⟨hwC, hwP⟩
      have htipS : w ∈ (H.state i.1.succ).tips := by rw [H.next i.1]; exact htip
      exact hn (H.tips_in_seed I ha i.1.succ htipS)
    have hb := (H.mixed i.1).phase_neighbours ha v hvF (H.mixedPart I ha k i) hD
      (i.2.cast (MixedBatch.path_count (S := H.state i.1.castSucc)).symm)
    have hsub : (H.mixedPart I ha k i).filter (G.Adj v) ⊆
        H.mixedPart I ha k i ∩ (H.mixedPath i).neighborsOn v := by
      intro w hw
      obtain ⟨hwP, hwAdj⟩ := Finset.mem_filter.mp hw
      exact Finset.mem_inter.mpr ⟨hwP, (neighborsOn_mem G _ _ _).mpr
        ⟨afterStart_subset _ (H.mixedPath_length_pos i) (H.mixedPart_subset I ha k i hwP), hwAdj⟩⟩
    exact (Finset.card_le_card hsub).trans hb
  · simp only [mixedPart, if_neg hi, Finset.filter_empty, Finset.card_empty, Nat.zero_le]

assert_no_sorry firstPath_inside_minus
assert_no_sorry firstTail_inside_time
assert_no_sorry mixedTail_inside_time
assert_no_sorry firstPart_subset
assert_no_sorry mixedPart_subset
assert_no_sorry firstPart_contained
assert_no_sorry mixedPart_contained
assert_no_sorry firstPart_bound
assert_no_sorry mixedPart_bound
#print axioms mixedPart_bound
end Sequence
end HadwigerConstant.History
