import HadwigerConstant.History.SequenceContributions
import HadwigerConstant.History.TwoFamilyCounting

/-!
# Global neighbour and density bounds from actual histories

The actual first-entry owner supplies a contribution on one of the two
saved path families. Nonexceptionality at the immediately preceding
snapshot bounds earlier neighbours. The same argument at the final
snapshot bounds exterior neighbours. The proved edge-charging theorem
then gives the complete hereditary density estimate7.506t.
-/

set_option autoImplicit false
namespace HadwigerConstant.History
open Graph Paths
open scoped Classical
universe u
variable {V : Type u} [Fintype V] {G : SimpleGraph V} {t a n : ℕ}
namespace Sequence
variable (H : Sequence G t a n) (I : InitialBatch G (H.state 0)) (ha : 1 ≤ a)

theorem snapshot_neighbours (k : ℕ) (v : V) (hv : v ∉ H.timeline k)
    (hvX : v ∉ H.excluded I ha) :
    (((H.retained I ha).filter (fun w => w ∈ H.timeline k ∧ G.Adj v w)).card : ℝ) <
      (3003 / 500 : ℝ) * t := by
  have hcover : ∀ w ∈ (H.retained I ha).filter (fun w => w ∈ H.timeline k ∧ G.Adj v w),
      (∃ i, w ∈ H.firstPart I ha k i) ∨ (∃ i, w ∈ H.mixedPart I ha k i) := by
    intro w hw
    obtain ⟨hwR, hwT, _⟩ := Finset.mem_filter.mp hw
    have hwTime := firstEntry_le H.timeline w k hwT
    rcases H.retained_path_owner I ha w hwR with ⟨i, hwP, htime⟩ | ⟨i, hwP, hwK, htime⟩
    · left
      refine ⟨i, ?_⟩
      have hi : H.firstTime I i ≤ k := htime.trans_le hwTime
      simp only [firstPart, if_pos hi, Finset.mem_filter]
      exact ⟨hwR, hwP⟩
    · right
      refine ⟨i, ?_⟩
      have hi : mixedTime i ≤ k := htime.trans_le hwTime
      simp only [mixedPart, if_pos hi, Finset.mem_filter]
      exact ⟨hwR, hwP, hwK⟩
  have h := two_family_charged_lt G (H.allFirstTail I) H.mixedTail
    (H.firstPart I ha k) (H.mixedPart I ha k) (H.timeline k) v
    ((H.retained I ha).filter (fun w => w ∈ H.timeline k ∧ G.Adj v w))
    (H.firstPart_subset I ha k) (H.mixedPart_subset I ha k)
    (H.firstPart_contained I ha k) (H.mixedPart_contained I ha k) hcover
    (fun w hw => (Finset.mem_filter.mp hw).2.2)
    (H.firstPart_bound I ha k v hv) (H.mixedPart_bound I ha k v hv)
    t (1 / 1000) hv (H.first_nonexceptional I ha v hvX k) (H.mixed_nonexceptional I ha v hvX k)
  calc
    _ < 6 * ((1 + (1 / 1000 : ℝ)) * t) := h
    _ = (3003 / 500 : ℝ) * t := by ring

theorem earlier_neighbours (v : V) (hv : v ∈ H.retained I ha) :
    (((H.retained I ha).filter (fun w => firstEntry H.timeline w < firstEntry H.timeline v ∧ G.Adj v w)).card : ℝ) ≤
      (3003 / 500 : ℝ) * t := by
  by_cases hz : firstEntry H.timeline v = 0
  · have he : (H.retained I ha).filter (fun w => firstEntry H.timeline w < firstEntry H.timeline v ∧ G.Adj v w) = ∅ := by
      apply Finset.eq_empty_of_forall_notMem
      intro w hw
      have h := (Finset.mem_filter.mp hw).2.1
      omega
    rw [he, Finset.card_empty, Nat.cast_zero]
    positivity
  · let k := firstEntry H.timeline v - 1
    have hvT : v ∉ H.timeline k := firstEntry_not_mem H.timeline v k (by dsimp [k]; omega)
    have hb := H.snapshot_neighbours I ha k v hvT (Finset.mem_sdiff.mp hv).2
    have hsub : (H.retained I ha).filter
        (fun w => firstEntry H.timeline w < firstEntry H.timeline v ∧ G.Adj v w) ⊆
        (H.retained I ha).filter (fun w => w ∈ H.timeline k ∧ G.Adj v w) := by
      intro w hw
      obtain ⟨hwR, hwTime, hwAdj⟩ := Finset.mem_filter.mp hw
      have hwF := (Finset.mem_sdiff.mp hwR).1
      have hwT := firstEntry_preceding H.timeline H.timeline_monotone v w
        ⟨2 * n, by rwa [H.timeline_final]⟩ hwTime
      exact Finset.mem_filter.mpr ⟨hwR, hwT, hwAdj⟩
    have hc : (((H.retained I ha).filter
        (fun w => firstEntry H.timeline w < firstEntry H.timeline v ∧ G.Adj v w)).card : ℝ) ≤
        ((H.retained I ha).filter (fun w => w ∈ H.timeline k ∧ G.Adj v w)).card := by
      exact_mod_cast Finset.card_le_card hsub
    exact (hc.trans_lt hb).le

theorem exterior_neighbours (v : V) (hv : v ∉ H.excluded I ha ∪ H.retained I ha) :
    (((H.retained I ha).filter (G.Adj v)).card : ℝ) ≤ (3003 / 500 : ℝ) * t := by
  have hvX : v ∉ H.excluded I ha := fun h => hv (Finset.mem_union_left _ h)
  have hvF : v ∉ (H.state (Fin.last n)).footprint := by
    intro hF
    exact hv (Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hF, hvX⟩))
  have hb := H.snapshot_neighbours I ha (2 * n) v (by rwa [H.timeline_final]) hvX
  have hsub : (H.retained I ha).filter (G.Adj v) ⊆
      (H.retained I ha).filter (fun w => w ∈ H.timeline (2 * n) ∧ G.Adj v w) := by
    intro w hw
    obtain ⟨hwR, hwAdj⟩ := Finset.mem_filter.mp hw
    exact Finset.mem_filter.mpr ⟨hwR, by rw [H.timeline_final]; exact (Finset.mem_sdiff.mp hwR).1, hwAdj⟩
  have hc : (((H.retained I ha).filter (G.Adj v)).card : ℝ) ≤
      ((H.retained I ha).filter (fun w => w ∈ H.timeline (2 * n) ∧ G.Adj v w)).card := by
    exact_mod_cast Finset.card_le_card hsub
  exact (hc.trans_lt hb).le

theorem retained_density (hat : a ≤ t) : ∀ Q ⊆ H.retained I ha,
    (edgeCount (G.induce (Q : Set V)) : ℝ) ≤ (3753 / 500 : ℝ) * t * Q.card := by
  have hatR : (a : ℝ) ≤ t := by exact_mod_cast hat
  have hd := hereditary_density_from_phases G (H.retained I ha) (firstEntry H.timeline) (2 * n + 1)
    (by intro v hv; have h := H.firstEntry_bound v (Finset.mem_sdiff.mp hv).1; omega)
    ((3003 / 500 : ℝ) * t) ((3 / 2 : ℝ) * t)
    (by
      intro k Q hQ
      have hbound := H.retained_phase_density I ha (H.excluded I ha) (H.seed_subset_excluded I ha) k
        (Q : Set V) (by
          intro v hv
          obtain ⟨hvR, hvP⟩ := Finset.mem_filter.mp (hQ hv)
          obtain ⟨hvF, hvX⟩ := Finset.mem_sdiff.mp hvR
          exact ⟨hvF, hvX, hvP⟩)
      have hbound' : (edgeCount (G.induce (Q : Set V)) : ℝ) ≤ (3 * (a : ℝ) / 2) * Q.card := by
        simpa only [edgeCount, SimpleGraph.edgeFinset_card, ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq, Set.ncard_coe_finset] using hbound
      calc
        (edgeCount (G.induce (Q : Set V)) : ℝ) ≤ (3 * (a : ℝ) / 2) * Q.card := hbound'
        _ ≤ (3 / 2 : ℝ) * t * Q.card :=
          mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _))
    (H.earlier_neighbours I ha)
  intro Q hQ
  have hb := hd Q hQ
  calc
    _ ≤ ((3003 / 500 : ℝ) * t + (3 / 2 : ℝ) * t) * Q.card := hb
    _ = (3753 / 500 : ℝ) * t * Q.card := by ring

assert_no_sorry snapshot_neighbours
assert_no_sorry earlier_neighbours
assert_no_sorry exterior_neighbours
assert_no_sorry retained_density
#print axioms retained_density
end Sequence
end HadwigerConstant.History
