import HadwigerConstant.History.FirstBatch
import HadwigerConstant.History.MixedTips
import HadwigerConstant.History.WeightedWitness

/-!
# One actual mixed-system step and its next footprint

The chosen mixed system minimises the paper's exact vertex weight in
the same induced ambient graph as the saved first system. Its selected
new tips, next footprint and new-region intersection are derived from
the paths, rather than supplied as invariants.
-/

set_option autoImplicit false
namespace HadwigerConstant.History
open Graph Paths Paths.RelativeAugmentation
open scoped Classical
universe u
variable {V : Type u} [Fintype V] {G : SimpleGraph V} {t a : ℕ} {S : FootprintState V a}

local notation "A₀" => ambient S.footprint S.tips
local notation "W₀" => liftFinset A₀ S.tips

structure MixedBatch (B : FirstBatch G t S) where
  region : Finset V
  region_disjoint : Disjoint region B.minusFootprint
  system : MixedSystem (G.induce A₀) W₀ (liftFinset A₀ region) (liftFinset A₀ B.district) (W₀).card
  minimum : system.IsMinimumWeight (liftFinset A₀ B.district ∪ MinCost.systemVertices B.system)

namespace MixedBatch
variable {B : FirstBatch G t S} (M : MixedBatch B)

local notation "C₀" => liftFinset A₀ M.region
local notation "T₀" => liftFinset A₀ B.district
local notation "K₀" => T₀ ∪ MinCost.systemVertices B.system

noncomputable def globalSystem := liftSystem G A₀ M.system.toPathSystem
noncomputable def globalTips : Finset V := (newTips M.system).image Subtype.val
noncomputable def plusFootprint : Finset V := B.minusFootprint ∪ MinCost.systemVertices M.globalSystem

theorem local_system_vertices : M.system.toPathSystem.vertices = M.system.vertices := by
  ext v
  rw [← MinCost.mem_systemVertices, M.system.toPathSystem_vertexSet, MixedSystem.mem_vertexSet]

theorem globalSystem_vertices : M.globalSystem.vertices = Subtype.val '' M.system.vertices := by
  rw [globalSystem, liftSystem_vertices, M.local_system_vertices]

theorem globalTips_card : M.globalTips.card = a := by
  rw [globalTips, Finset.card_image_of_injective _ Subtype.val_injective, newTips_card, S.ambient_tip_count]

theorem globalTips_subset_region : M.globalTips ⊆ M.region := by
  intro v hv
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hv
  exact (mem_liftFinset _ _ x).mp (newTips_subset_C M.system hx)

theorem globalTips_in_system : (M.globalTips : Set V) ⊆ M.globalSystem.vertices := by
  intro v hv
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hv
  have hstart : ∃ i : Fin (W₀).card, (M.system.path (.inr i)).start = x := by
    simpa only [newTips, Finset.mem_image, Finset.mem_univ, true_and] using hx
  obtain ⟨i, hix⟩ := hstart
  rw [M.globalSystem_vertices]
  refine ⟨x, ⟨.inr i, ?_⟩, rfl⟩
  exact hix ▸ (M.system.path (.inr i)).start_mem

theorem local_old_new_disjoint : Disjoint W₀ C₀ := by
  apply Finset.disjoint_left.mpr
  intro x hxW hxC
  have hxOld := (mem_liftFinset _ _ x).mp hxW
  have hxNew := (mem_liftFinset _ _ x).mp hxC
  exact Finset.disjoint_left.mp M.region_disjoint hxNew
    (Finset.mem_union_right _ (B.tips_in_zeroCost hxOld))

theorem region_inside_ambient : (M.region : Set V) ⊆ A₀ := by
  intro v hv
  have hvF : v ∉ S.footprint := fun h => Finset.disjoint_left.mp M.region_disjoint hv
    (Finset.mem_union_left _ h)
  exact fun h => hvF (Finset.mem_sdiff.mp h).1

theorem region_meets_system : (M.region : Set V) ∩ M.globalSystem.vertices = (M.globalTips : Set V) := by
  ext v
  constructor
  · rintro ⟨hvC, hvP⟩
    rw [M.globalSystem_vertices] at hvP
    obtain ⟨x, hx, rfl⟩ := hvP
    have hxC : x ∈ C₀ := (mem_liftFinset _ _ x).mpr hvC
    have hxTip : x ∈ newTips M.system := by
      change x ∈ (newTips M.system : Set A₀)
      rw [← mixed_meets_C_only_tips M.system M.local_old_new_disjoint]
      exact ⟨hx, hxC⟩
    exact Finset.mem_image.mpr ⟨x, hxTip, rfl⟩
  · intro hv
    exact ⟨M.globalTips_subset_region hv, M.globalTips_in_system hv⟩

theorem region_intersection : (M.region : Set V) ∩ (M.plusFootprint : Set V) = (M.globalTips : Set V) := by
  have hdisj : Disjoint (M.region : Set V) (B.minusFootprint : Set V) := by simpa using M.region_disjoint
  have hsystem : (MinCost.systemVertices M.globalSystem : Set V) = M.globalSystem.vertices := by
    ext v
    exact MinCost.mem_systemVertices M.globalSystem v
  rw [plusFootprint, Finset.coe_union, hsystem, Set.inter_union_distrib_left,
    Set.disjoint_iff_inter_eq_empty.mp hdisj, Set.empty_union, M.region_meets_system]

noncomputable def nextState : FootprintState V a where
  footprint := M.plusFootprint
  tips := M.globalTips
  tips_subset := by
    intro v hv
    exact Finset.mem_union_right _ ((MinCost.mem_systemVertices M.globalSystem v).mpr (M.globalTips_in_system hv))
  tips_card := M.globalTips_card

theorem old_footprint_retained : S.footprint ⊆ M.nextState.footprint :=
  Finset.subset_union_left.trans Finset.subset_union_left

theorem mixed_old_contact (i : Fin (Fintype.card (W₀ ⊕ Fin (W₀).card))) (v : V)
    (hv : v ∈ (M.globalSystem.path i).vertices) (hvF : v ∈ S.footprint) :
    v = (M.globalSystem.path i).start := by
  change v ∈ (liftPath G A₀ (M.system.toPathSystem.path i)).vertices at hv
  rw [liftPath_vertices] at hv
  obtain ⟨x, hx, rfl⟩ := hv
  have hxW : x ∈ W₀ := (mem_liftFinset _ _ x).mpr (ambient_old_is_tip _ _ x.property hvF)
  have he := M.system.Z_only_start _ x hx hxW
  exact congrArg Subtype.val he

theorem new_phase_identity : M.globalSystem.vertices \ (B.minusFootprint : Set V) =
    M.globalSystem.vertices \ (B.zeroCost : Set V) := by
  apply B.mixed_new_phase_identity
  intro v hv
  obtain ⟨i, hi⟩ := hv
  exact liftPath_inside G A₀ (M.system.toPathSystem.path i) hi

assert_no_sorry local_system_vertices
assert_no_sorry globalSystem_vertices
assert_no_sorry globalTips_card
assert_no_sorry globalTips_subset_region
assert_no_sorry globalTips_in_system
assert_no_sorry local_old_new_disjoint
assert_no_sorry region_inside_ambient
assert_no_sorry region_meets_system
assert_no_sorry region_intersection
assert_no_sorry old_footprint_retained
assert_no_sorry mixed_old_contact
assert_no_sorry new_phase_identity
#print axioms region_intersection
end MixedBatch
end HadwigerConstant.History
