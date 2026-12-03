import HadwigerConstant.History.MixedCertificate
import HadwigerConstant.History.NeighbourCounting

/-!
# Actual per-phase estimates for first and mixed batches

The weighted bound is applied only to the mixed batch's new positive-cost
vertices. An unselected vertex of the new region has no neighbours in
this part after the actual deleted set is removed. Every other exterior
vertex has at most three such neighbours on each saved path.
-/

set_option autoImplicit false
namespace HadwigerConstant.History
open Graph Paths Paths.RelativeAugmentation
open scoped Classical
universe u
variable {V : Type u} [Fintype V] {G : SimpleGraph V} {t a : ℕ} {S : FootprintState V a}

namespace MixedBatch
variable {B : FirstBatch G t S} (M : MixedBatch B)

theorem phase_density (ha : 1 ≤ a) (U : Set V)
    (hU : U ⊆ M.globalSystem.vertices \ (B.minusFootprint : Set V))
    (htips : Disjoint U (M.globalTips : Set V)) :
    (edgeCount (G.induce U) : ℝ) ≤ (3 * (a : ℝ) / 2) * Fintype.card U := by
  apply M.new_phase_density ha U
  intro v hv
  have hp := hU hv
  refine ⟨hp.1, fun h => hp.2 (Finset.mem_union_right _ h), ?_⟩
  intro hC
  have hvTip := M.region_meets_system ▸ (show v ∈ (M.region : Set V) ∩ M.globalSystem.vertices from ⟨hC, hp.1⟩)
  exact Set.disjoint_left.mp htips hv hvTip

theorem phase_neighbours (ha : 1 ≤ a) (v : V) (hv : v ∉ M.plusFootprint)
    (D : Finset V) (hD : ∀ w ∈ D,
      w ∈ M.globalSystem.vertices ∧ w ∉ B.zeroCost ∧ w ∉ M.region ∧ w ∉ M.globalDeleted ha)
    (i : Fin (Fintype.card
      (liftFinset (ambient S.footprint S.tips) S.tips ⊕
        Fin (liftFinset (ambient S.footprint S.tips) S.tips).card))) :
    ((D ∩ (M.globalSystem.path i).neighborsOn v).card) ≤ 3 := by
  have hvP : v ∉ M.globalSystem.vertices := by
    intro hp
    exact hv (Finset.mem_union_right _ ((MinCost.mem_systemVertices _ v).mpr hp))
  have hvK : v ∉ B.zeroCost := by
    intro hk
    exact hv (Finset.mem_union_left _ (Finset.mem_union_right _ hk))
  by_cases hvC : v ∈ M.region
  · have he : D ∩ (M.globalSystem.path i).neighborsOn v = ∅ := by
      apply Finset.eq_empty_of_forall_notMem
      intro w hw
      obtain ⟨hwD, hwN⟩ := Finset.mem_inter.mp hw
      have h := hD w hwD
      exact M.unused_region ha v hvC hvP w h.1 h.2.1 h.2.2.1 h.2.2.2
        ((neighborsOn_mem G _ _ _).mp hwN).2
    rw [he]
    simp
  · have hvA : v ∈ ambient S.footprint S.tips := by
      intro hbad
      exact hv (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_sdiff.mp hbad).1))
    have hsub : D ∩ (M.globalSystem.path i).neighborsOn v ⊆
        ((M.globalSystem.path i).neighborsOn v) \ B.zeroCost := by
      intro w hw
      obtain ⟨hwD, hwN⟩ := Finset.mem_inter.mp hw
      exact Finset.mem_sdiff.mpr ⟨hwN, (hD w hwD).2.1⟩
    exact (Finset.card_le_card hsub).trans (M.exterior_neighbours ha v hvA hvK hvC hvP i)

assert_no_sorry phase_density
assert_no_sorry phase_neighbours
#print axioms phase_neighbours
end MixedBatch
end HadwigerConstant.History
