import HadwigerConstant.History.SequenceCounts
import HadwigerConstant.History.Timeline
import HadwigerConstant.History.PhaseBounds

/-!
# The actual hereditary density of every first-entry phase

Deleting the seed removes districts, all tips and all saved path ends.
The remaining initial and first phases are subsets of their actual
minimum-length systems. The remaining mixed phases are precisely the
positive-cost part outside the selected new tips.
-/

set_option autoImplicit false
namespace HadwigerConstant.History
open Graph Paths
open scoped Classical
universe u
variable {V : Type u} [Fintype V] {G : SimpleGraph V} {t a n : ℕ}
namespace Sequence
variable (H : Sequence G t a n) (I : InitialBatch G (H.state 0)) (ha : 1 ≤ a)

theorem district_in_seed (i : Fin n) : (H.first i).district ⊆ H.seed I ha := by
  intro v hv
  exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
    (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, hv⟩)))

theorem tips_in_seed (i : Fin (n + 1)) : (H.state i).tips ⊆ H.seed I ha := by
  intro v hv
  exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _
    (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, hv⟩)))

theorem deleted_in_seed (i : Fin n) : (H.mixed i).globalDeleted ha ⊆ H.seed I ha := by
  intro v hv
  exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, hv⟩)

theorem initialEnds_in_seed : systemEnds I.globalSystem ⊆ H.seed I ha := by
  intro v hv
  exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_union_left _ hv))

theorem firstEnds_in_seed (i : Fin n) : systemEnds (H.first i).globalSystem ⊆ H.seed I ha := by
  intro v hv
  exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_union_right _
    (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, Finset.mem_union_left _ hv⟩)))

theorem mixedEnds_in_seed (i : Fin n) : systemEnds (H.mixed i).globalSystem ⊆ H.seed I ha := by
  intro v hv
  exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_union_right _
    (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, Finset.mem_union_right _ hv⟩)))

theorem retained_phase_density (X : Finset V) (hseed : H.seed I ha ⊆ X)
    (k : ℕ) (U : Set V)
    (hU : ∀ v ∈ U, v ∈ (H.state (Fin.last n)).footprint ∧ v ∉ X ∧ firstEntry H.timeline v = k) :
    (edgeCount (G.induce U) : ℝ) ≤ (3 * (a : ℝ) / 2) * Fintype.card U := by
  have hphase : U ⊆ (H.timeline k : Set V) \ (if k = 0 then ∅ else (H.timeline (k - 1) : Set V)) := by
    intro v hv
    have he := (hU v hv).2.2
    have hm := firstEntry_mem H.timeline v ⟨2 * n, by rw [H.timeline_final]; exact (hU v hv).1⟩
    rw [he] at hm
    refine ⟨hm, ?_⟩
    split_ifs with hk
    · exact Set.notMem_empty v
    · exact firstEntry_not_mem H.timeline v _ (by omega)
  by_cases hk : k ≤ 2 * n
  · by_cases hk0 : k = 0
    · apply I.density U
      intro v hv
      have hF := (hphase hv).1
      rw [hk0, H.timeline_zero, I.footprint_eq] at hF
      rcases Finset.mem_union.mp hF with hf | hp
      · exact ((hU v hv).2.1 (hseed (H.tips_in_seed I ha 0 (I.fixed_subset hf)))).elim
      · exact (MinCost.mem_systemVertices I.globalSystem v).mp hp
    · by_cases hodd : k % 2 = 1
      · let i : Fin n := ⟨k / 2, by omega⟩
        have he : k = 2 * i.val + 1 := by dsimp [i]; omega
        have heprev : k - 1 = 2 * i.castSucc.val := by dsimp [i]; omega
        apply (H.first i).density ha U
        intro v hv
        have hp := hphase hv
        rw [he, H.timeline_odd i] at hp
        have hprev : v ∉ (H.state i.castSucc).footprint := by
          have h := (hphase hv).2
          simpa only [if_neg hk0, heprev, H.timeline_even i.castSucc, Finset.mem_coe] using h
        rcases Finset.mem_union.mp hp.1 with hF | hK
        · exact (hprev hF).elim
        · rcases Finset.mem_union.mp hK with hJ | hP
          · exact ((hU v hv).2.1 (hseed (H.district_in_seed I ha i hJ))).elim
          · exact (MinCost.mem_systemVertices _ v).mp hP
      · let i : Fin n := ⟨k / 2 - 1, by omega⟩
        have he : k = 2 * i.succ.val := by dsimp [i]; omega
        have heprev : k - 1 = 2 * i.val + 1 := by dsimp [i]; omega
        apply (H.mixed i).phase_density ha U
        · intro v hv
          have hp := hphase hv
          have hpNow : v ∈ (H.state i.succ).footprint := by
            have h := hp.1
            rwa [he, H.timeline_even i.succ] at h
          have hpPrev : v ∉ (H.first i).minusFootprint := by
            have h := hp.2
            simpa only [if_neg hk0, heprev, H.timeline_odd i, Finset.mem_coe] using h
          rw [H.next i] at hpNow
          rcases Finset.mem_union.mp hpNow with hOld | hNew
          · exact (hpPrev hOld).elim
          · exact ⟨(MinCost.mem_systemVertices _ v).mp hNew, hpPrev⟩
        · apply Set.disjoint_left.mpr
          intro v hv htip
          have htipState : v ∈ (H.state i.succ).tips := by
            rw [H.next i]
            exact htip
          exact (hU v hv).2.1 (hseed (H.tips_in_seed I ha i.succ htipState))
  · have he : U = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      intro v hv
      have hb := H.firstEntry_bound v (hU v hv).1
      have hp := (hU v hv).2.2
      omega
    rw [he]
    have hbot : G.induce (∅ : Set V) = ⊥ := by ext v w; exact isEmptyElim v
    simp [hbot, edgeCount]

assert_no_sorry district_in_seed
assert_no_sorry tips_in_seed
assert_no_sorry deleted_in_seed
assert_no_sorry initialEnds_in_seed
assert_no_sorry firstEnds_in_seed
assert_no_sorry mixedEnds_in_seed
assert_no_sorry retained_phase_density
#print axioms retained_phase_density
end Sequence
end HadwigerConstant.History
