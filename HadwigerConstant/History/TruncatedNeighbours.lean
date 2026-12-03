import HadwigerConstant.History.TruncatedPhases

/-!
# The final-snapshot neighbour count for a truncated history

The first contraction family contains every old first path and the
final truncated first paths. Old mixed contributions retain the same
zero-cost exclusions. Applying the two-family count to this extended
family bounds all exterior neighbours by6.006t, with no extra charge
for the final batch.
-/

set_option autoImplicit false
namespace HadwigerConstant.History
open Graph Paths
open scoped Classical
universe u
variable {V : Type u} [Fintype V] {G : SimpleGraph V} {t a n : ℕ}
namespace Truncated
variable (H : Sequence G t a n) (I : InitialBatch G (H.state 0))
  (ha : 1 ≤ a) (B : FirstBatch G t (H.state (Fin.last n)))

noncomputable def lastPart (i : Fin a) : Finset V := (newPart H I ha B).filter (fun w => w ∈ (lastTail H B i).vertices)

noncomputable def firstPart : (I.Index ⊕ (Fin n × Fin a)) ⊕ Fin a → Finset V
  | .inl i => H.firstPart I ha (2 * n) i
  | .inr i => lastPart H I ha B i

theorem firstPart_subset (i : (I.Index ⊕ (Fin n × Fin a)) ⊕ Fin a) :
    (firstPart H I ha B i : Set V) ⊆ (firstTail H I B i).vertices := by
  cases i with
  | inl i => exact H.firstPart_subset I ha _ i
  | inr i => exact fun _ hw => (Finset.mem_filter.mp hw).2

theorem lastTail_inside (i : Fin a) : (lastTail H B i).vertices ⊆ (B.minusFootprint : Set V) := by
  intro w hw
  exact Finset.mem_union_right _ (Finset.mem_union_right _
    ((MinCost.mem_systemVertices _ w).mpr ⟨_, afterStart_subset _ (B.length_pos _) hw⟩))

theorem firstPart_contained (i : (I.Index ⊕ (Fin n × Fin a)) ⊕ Fin a)
    (hi : (firstPart H I ha B i).Nonempty) :
    (firstTail H I B i).vertices ⊆ (B.minusFootprint : Set V) := by
  cases i with
  | inl i =>
    have hb := H.firstPart_contained I ha (2 * n) i hi
    rw [H.timeline_final] at hb
    exact hb.trans (old_footprint_subset H B)
  | inr i => exact lastTail_inside H B i

theorem mixedPart_contained (i : Fin n × Fin (2 * a))
    (hi : (H.mixedPart I ha (2 * n) i).Nonempty) :
    (H.mixedTail i).vertices ⊆ (B.minusFootprint : Set V) := by
  have hb := H.mixedPart_contained I ha (2 * n) i hi
  rw [H.timeline_final] at hb
  exact hb.trans (old_footprint_subset H B)

theorem firstPart_bound (v : V) (hv : v ∉ B.minusFootprint)
    (i : (I.Index ⊕ (Fin n × Fin a)) ⊕ Fin a) :
    ((firstPart H I ha B i).filter (G.Adj v)).card ≤ 3 := by
  cases i with
  | inl i =>
    apply H.firstPart_bound I ha (2 * n) v _ i
    rw [H.timeline_final]
    exact fun h => hv (old_footprint_subset H B h)
  | inr i =>
    have hvA : v ∈ ambient (H.state (Fin.last n)).footprint (H.state (Fin.last n)).tips := by
      intro h
      exact hv (Finset.mem_union_left _ (Finset.mem_sdiff.mp h).1)
    have hvP : v ∉ B.globalSystem.vertices := by
      intro h
      exact hv (Finset.mem_union_right _ (Finset.mem_union_right _ ((MinCost.mem_systemVertices _ v).mpr h)))
    have hb := B.exterior_neighbours v hvA hvP (i.cast (H.state (Fin.last n)).ambient_tip_count.symm)
    have hsub : (lastPart H I ha B i).filter (G.Adj v) ⊆ (lastPath H B i).neighborsOn v := by
      intro w hw
      obtain ⟨hwPart, hwAdj⟩ := Finset.mem_filter.mp hw
      have hwTail := (Finset.mem_filter.mp hwPart).2
      exact (neighborsOn_mem G _ _ _).mpr ⟨afterStart_subset _ (B.length_pos _) hwTail, hwAdj⟩
    exact (Finset.card_le_card hsub).trans hb

theorem part_cover (w : V) (hw : w ∈ retained H I ha B) :
    (∃ i, w ∈ firstPart H I ha B i) ∨ (∃ i, w ∈ H.mixedPart I ha (2 * n) i) := by
  by_cases hwOld : w ∈ (H.state (Fin.last n)).footprint
  · have hwR : w ∈ H.retained I ha := oldPart_subset H I ha B (Finset.mem_inter.mpr ⟨hw, hwOld⟩)
    have htime := H.firstEntry_bound w hwOld
    rcases H.retained_path_owner I ha w hwR with ⟨i, hwP, hi⟩ | ⟨i, hwP, hwK, hi⟩
    · left
      refine ⟨.inl i, ?_⟩
      have hiTime : H.firstTime I i ≤ 2 * n := hi.trans_le htime
      simp only [firstPart, Sequence.firstPart, if_pos hiTime, Finset.mem_filter]
      exact ⟨hwR, hwP⟩
    · right
      refine ⟨i, ?_⟩
      have hiTime : Sequence.mixedTime i ≤ 2 * n := hi.trans_le htime
      simp only [Sequence.mixedPart, if_pos hiTime, Finset.mem_filter]
      exact ⟨hwR, hwP, hwK⟩
  · obtain ⟨i, hi⟩ := newPart_covered H I ha B w (Finset.mem_sdiff.mpr ⟨hw, hwOld⟩)
    left
    exact ⟨.inr i, Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨hw, hwOld⟩, hi⟩⟩

theorem final_neighbours (v : V) (hv : v ∉ B.minusFootprint) (hvX : v ∉ excluded H I ha B) :
    (((retained H I ha B).filter (G.Adj v)).card : ℝ) < (3003 / 500 : ℝ) * t := by
  have hvOld : v ∉ H.timeline (2 * n) := by
    rw [H.timeline_final]
    exact fun h => hv (old_footprint_subset H B h)
  have hne : v ∉ exceptional G (firstTail H I B) B.minusFootprint t (1 / 1000) := by
    intro h
    apply hvX
    exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr
      ⟨.inr (), Finset.mem_univ _, Finset.mem_union_left _ h⟩)
  have hneQ : v ∉ exceptional G H.mixedTail B.minusFootprint t (1 / 1000) := by
    intro h
    apply hvX
    exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr
      ⟨.inr (), Finset.mem_univ _, Finset.mem_union_right _ h⟩)
  have hb := two_family_charged_lt G (firstTail H I B) H.mixedTail
    (firstPart H I ha B) (H.mixedPart I ha (2 * n)) B.minusFootprint v
    ((retained H I ha B).filter (G.Adj v))
    (firstPart_subset H I ha B) (H.mixedPart_subset I ha (2 * n))
    (firstPart_contained H I ha B) (mixedPart_contained H I ha B)
    (fun w hw => part_cover H I ha B w (Finset.mem_filter.mp hw).1)
    (fun w hw => (Finset.mem_filter.mp hw).2)
    (firstPart_bound H I ha B v hv) (H.mixedPart_bound I ha (2 * n) v hvOld)
    t (1 / 1000) hv hne hneQ
  calc
    _ < 6 * ((1 + (1 / 1000 : ℝ)) * t) := hb
    _ = (3003 / 500 : ℝ) * t := by ring

theorem exterior_neighbours (v : V) (hv : v ∉ excluded H I ha B ∪ retained H I ha B) :
    (((retained H I ha B).filter (G.Adj v)).card : ℝ) ≤ (3003 / 500 : ℝ) * t := by
  have hvX : v ∉ excluded H I ha B := fun h => hv (Finset.mem_union_left _ h)
  have hvF : v ∉ B.minusFootprint := by
    intro h
    exact hv (Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨h, hvX⟩))
  exact (final_neighbours H I ha B v hvF hvX).le

assert_no_sorry firstPart_subset
assert_no_sorry lastTail_inside
assert_no_sorry firstPart_contained
assert_no_sorry mixedPart_contained
assert_no_sorry firstPart_bound
assert_no_sorry part_cover
assert_no_sorry final_neighbours
assert_no_sorry exterior_neighbours
#print axioms exterior_neighbours
end Truncated
end HadwigerConstant.History
