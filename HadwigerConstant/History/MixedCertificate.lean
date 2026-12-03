import HadwigerConstant.History.MixedBatch

/-!
# The actual weighted certificate for a saved mixed batch

The deleted set and all6.6 conclusions come from the specified minimum
stored in MixedBatch. Its local zero-cost set is identified exactly with
the saved zero-cost set in G. In particular the actual mixed phase has
the claimed hereditary density after the selected new tips are removed.
-/

set_option autoImplicit false
namespace HadwigerConstant.History
open Graph Paths Paths.RelativeAugmentation
open scoped Classical
universe u
variable {V : Type u} [Fintype V] {G : SimpleGraph V} {t a : ℕ} {S : FootprintState V a}

local notation "A₀" => ambient S.footprint S.tips
local notation "W₀" => liftFinset A₀ S.tips

namespace FirstBatch
variable (B : FirstBatch G t S)

omit [Fintype V] in
theorem district_inside_ambient : (B.district : Set V) ⊆ A₀ := by
  intro v hv hbad
  exact Finset.disjoint_left.mp B.district_disjoint hv (Finset.mem_sdiff.mp hbad).1

theorem zeroCost_image :
    (liftFinset A₀ B.district ∪ MinCost.systemVertices B.system).image Subtype.val = B.zeroCost := by
  have hQimage : (MinCost.systemVertices B.system).image Subtype.val =
      MinCost.systemVertices B.globalSystem := by
    ext v
    simp only [Finset.mem_image, MinCost.mem_systemVertices]
    rw [globalSystem, liftSystem_vertices]
    rfl
  rw [Finset.image_union, liftFinset_image _ _ B.district_inside_ambient, hQimage]
  rfl

end FirstBatch

namespace MixedBatch
variable {B : FirstBatch G t S} (M : MixedBatch B)
local notation "C₀" => liftFinset A₀ M.region
local notation "T₀" => liftFinset A₀ B.district
local notation "K₀" => T₀ ∪ MinCost.systemVertices B.system

theorem local_zeroCost_mem (v : A₀) : v ∈ K₀ ↔ v.val ∈ B.zeroCost := by
  constructor
  · intro hv
    rw [← B.zeroCost_image]
    exact Finset.mem_image.mpr ⟨v, hv, rfl⟩
  · intro hv
    rw [← B.zeroCost_image] at hv
    obtain ⟨x, hx, hxv⟩ := Finset.mem_image.mp hv
    exact (Subtype.ext hxv) ▸ hx

structure Certificate where
  deleted : Finset A₀
  deleted_subset : ∀ v ∈ deleted, v ∈ M.system.vertices ∧ v ∉ K₀ ∧ v ∉ C₀
  deleted_card : deleted.card ≤ (W₀).card
  unused_region : ∀ v ∈ C₀, v ∉ M.system.vertices → ∀ w ∈ M.system.vertices,
    w ∉ K₀ → w ∉ C₀ → w ∉ deleted → ¬ (G.induce A₀).Adj v w
  exterior : ∀ v, v ∉ K₀ → v ∉ C₀ → v ∉ M.system.vertices → ∀ i : W₀ ⊕ Fin (W₀).card,
    (((M.system.path i).neighborsOn v) \ K₀).card ≤ 3
  density : ∀ U : Set A₀, (∀ v ∈ U, v ∈ M.system.vertices ∧ v ∉ K₀ ∧ v ∉ C₀) →
    (edgeCount ((G.induce A₀).induce U) : ℝ) ≤
      ((3 * ((W₀).card : ℝ) - 1) / 2) * Fintype.card U

noncomputable def certificate (ha : 1 ≤ a) : Certificate M := by
  have hstrict : Menger.IsABSystem B.system := by
    intro i
    exact ⟨B.system.start_mem i, B.system.finish_mem i,
      fun v hv hW => PathSystem.IsMinimum.start_unique B.system B.minimum i v hv hW,
      fun v hv hT => PathSystem.IsMinimum.finish_unique B.system B.minimum i v hv hT⟩
  have havoid : ∀ v ∈ B.system.vertices, v ∉ C₀ := by
    intro v hv hvC
    have hvGlobal : v.val ∈ B.globalSystem.vertices := by
      rw [FirstBatch.globalSystem, liftSystem_vertices]
      exact ⟨v, hv, rfl⟩
    exact Finset.disjoint_left.mp M.region_disjoint ((mem_liftFinset _ _ v).mp hvC)
      (Finset.mem_union_right _ (Finset.mem_union_right _ ((MinCost.mem_systemVertices B.globalSystem v.val).mpr hvGlobal)))
  have hCT : Disjoint C₀ T₀ := by
    apply Finset.disjoint_left.mpr
    intro v hvC hvT
    exact Finset.disjoint_left.mp M.region_disjoint ((mem_liftFinset _ _ v).mp hvC)
      (Finset.mem_union_right _ (Finset.mem_union_left _ ((mem_liftFinset _ _ v).mp hvT)))
  have haLocal : 1 ≤ (W₀).card := by rw [S.ambient_tip_count]; exact ha
  let hex := weighted_witness_for_minimum B.system hstrict havoid hCT haLocal M.system (by
    convert M.minimum using 1
    ext v
    simp only [Finset.mem_union])
  exact
    { deleted := hex.choose
      deleted_subset := by simpa only [Finset.mem_union] using hex.choose_spec.1
      deleted_card := hex.choose_spec.2.1
      unused_region := by simpa only [Finset.mem_union] using hex.choose_spec.2.2.1
      exterior := by
        intro v hvK hvC hvP i
        have h := hex.choose_spec.2.2.2.1 v (by simpa only [Finset.mem_union] using hvK) hvC hvP i
        convert h using 1
        congr 1
        ext w
        simp only [Finset.mem_sdiff, Finset.mem_union]
      density := by simpa only [Finset.mem_union] using hex.choose_spec.2.2.2.2 }

noncomputable def globalDeleted (ha : 1 ≤ a) : Finset V := (M.certificate ha).deleted.image Subtype.val

theorem globalDeleted_card (ha : 1 ≤ a) : (M.globalDeleted ha).card ≤ a := by
  rw [globalDeleted, Finset.card_image_of_injective _ Subtype.val_injective]
  exact (M.certificate ha).deleted_card.trans_eq S.ambient_tip_count

theorem globalDeleted_subset (ha : 1 ≤ a) : ∀ v ∈ M.globalDeleted ha,
    v ∈ M.globalSystem.vertices ∧ v ∉ B.zeroCost ∧ v ∉ M.region := by
  intro v hv
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hv
  have h := (M.certificate ha).deleted_subset x hx
  refine ⟨?_, ?_, ?_⟩
  · rw [M.globalSystem_vertices]
    exact ⟨x, h.1, rfl⟩
  · exact fun hxK => h.2.1 ((local_zeroCost_mem x).mpr hxK)
  · exact fun hxC => h.2.2 ((mem_liftFinset _ _ x).mpr hxC)

theorem new_phase_density (ha : 1 ≤ a) (U : Set V)
    (hU : ∀ v ∈ U, v ∈ M.globalSystem.vertices ∧ v ∉ B.zeroCost ∧ v ∉ M.region) :
    (edgeCount (G.induce U) : ℝ) ≤ (3 * (a : ℝ) / 2) * Fintype.card U := by
  have hUA : U ⊆ A₀ := by
    intro v hv
    rw [M.globalSystem_vertices] at hU
    obtain ⟨x, _, rfl⟩ := (hU v hv).1
    exact x.property
  have hlocal : ∀ v ∈ ({v : A₀ | v.val ∈ U} : Set A₀),
      v ∈ M.system.vertices ∧ v ∉ K₀ ∧ v ∉ C₀ := by
    intro v hv
    have h := hU v.val hv
    have hvP : v ∈ M.system.vertices := by
      rw [M.globalSystem_vertices] at h
      obtain ⟨x, hx, hxv⟩ := h.1
      exact (Subtype.ext hxv) ▸ hx
    exact ⟨hvP, fun hK => h.2.1 ((local_zeroCost_mem v).mp hK),
      fun hC => h.2.2 ((mem_liftFinset _ _ v).mp hC)⟩
  have hbound := induced_density_transport G A₀ U hUA _ ((M.certificate ha).density _ hlocal)
  rw [S.ambient_tip_count] at hbound
  nlinarith [show (0 : ℝ) ≤ Fintype.card U from Nat.cast_nonneg _]


theorem unused_region (ha : 1 ≤ a) (v : V) (hvC : v ∈ M.region)
    (hvP : v ∉ M.globalSystem.vertices) (w : V) (hwP : w ∈ M.globalSystem.vertices)
    (hwK : w ∉ B.zeroCost) (hwC : w ∉ M.region) (hwE : w ∉ M.globalDeleted ha) :
    ¬ G.Adj v w := by
  let x : A₀ := ⟨v, M.region_inside_ambient hvC⟩
  obtain ⟨y, hy, hyv⟩ := M.globalSystem_vertices ▸ hwP
  have hxP : x ∉ M.system.vertices := by
    intro hx
    apply hvP
    rw [M.globalSystem_vertices]
    exact ⟨x, hx, rfl⟩
  have hyE : y ∉ (M.certificate ha).deleted := by
    intro he
    apply hwE
    exact Finset.mem_image.mpr ⟨y, he, hyv⟩
  have hn := (M.certificate ha).unused_region x ((mem_liftFinset _ _ x).mpr hvC) hxP
    y hy (fun h => hwK (hyv ▸ (local_zeroCost_mem y).mp h))
    (fun h => hwC (hyv ▸ (mem_liftFinset _ _ y).mp h)) hyE
  exact fun h => hn (by change G.Adj x.val y.val; simpa only [x, hyv] using h)

theorem exterior_neighbours (ha : 1 ≤ a) (v : V) (hvA : v ∈ A₀)
    (hvK : v ∉ B.zeroCost) (hvC : v ∉ M.region) (hvP : v ∉ M.globalSystem.vertices)
    (i : Fin (Fintype.card (W₀ ⊕ Fin (W₀).card))) :
    (((M.globalSystem.path i).neighborsOn v) \ B.zeroCost).card ≤ 3 := by
  let x : A₀ := ⟨v, hvA⟩
  have hxP : x ∉ M.system.vertices := by
    intro hx
    apply hvP
    rw [M.globalSystem_vertices]
    exact ⟨x, hx, rfl⟩
  have hbound := (M.certificate ha).exterior x
    (fun h => hvK ((local_zeroCost_mem x).mp h))
    (fun h => hvC ((mem_liftFinset _ _ x).mp h)) hxP
    ((Fintype.equivFin (W₀ ⊕ Fin (W₀).card)).symm i)
  have hset : ((M.globalSystem.path i).neighborsOn v) \ B.zeroCost =
      (((M.system.toPathSystem.path i).neighborsOn x) \ K₀).image Subtype.val := by
    change ((liftPath G A₀ (M.system.toPathSystem.path i)).neighborsOn x.val) \ B.zeroCost = _
    rw [liftPath_neighborsOn]
    ext w
    simp only [Finset.mem_sdiff, Finset.mem_image]
    constructor
    · rintro ⟨⟨y, hy, rfl⟩, hyK⟩
      exact ⟨y, ⟨hy, fun h => hyK ((local_zeroCost_mem y).mp h)⟩, rfl⟩
    · rintro ⟨y, ⟨hy, hyK⟩, rfl⟩
      exact ⟨⟨y, hy, rfl⟩, fun h => hyK ((local_zeroCost_mem y).mpr h)⟩
  rw [hset, Finset.card_image_of_injective _ Subtype.val_injective]
  exact hbound

theorem start_old_or_new (i : Fin (Fintype.card (W₀ ⊕ Fin (W₀).card))) :
    (M.globalSystem.path i).start ∈ S.tips ∨ (M.globalSystem.path i).start ∈ M.region := by
  have h := M.system.toPathSystem.start_mem i
  have hsplit : (M.system.toPathSystem.path i).start ∈ W₀ ∨
      (M.system.toPathSystem.path i).start ∈ C₀ := by
    simpa only [Finset.mem_coe, Finset.mem_union] using h
  rcases hsplit with hW | hC
  · exact Or.inl ((mem_liftFinset _ _ _).mp hW)
  · exact Or.inr ((mem_liftFinset _ _ _).mp hC)

theorem finish_district (i : Fin (Fintype.card (W₀ ⊕ Fin (W₀).card))) :
    (M.globalSystem.path i).finish ∈ B.district :=
  (mem_liftFinset _ _ _).mp (M.system.toPathSystem.finish_mem i)

theorem length_pos (i : Fin (Fintype.card (W₀ ⊕ Fin (W₀).card))) :
    0 < (M.globalSystem.path i).length := by
  have hST : Disjoint ((S.tips ∪ M.region : Finset V) : Set V) (B.district : Set V) := by
    apply Set.disjoint_left.mpr
    intro v hvST hvT
    rcases Finset.mem_union.mp hvST with hvS | hvC
    · exact Finset.disjoint_left.mp B.district_disjoint hvT (S.tips_subset hvS)
    · exact Finset.disjoint_left.mp M.region_disjoint hvC
        (Finset.mem_union_right _ (Finset.mem_union_left _ hvT))
  exact path_length_pos_of_disjoint_ends _ hST
    (by rcases M.start_old_or_new i with h | h
        · exact Finset.mem_union_left _ h
        · exact Finset.mem_union_right _ h)
    (M.finish_district i)

omit [Fintype V] in
theorem path_count : Fintype.card (W₀ ⊕ Fin (W₀).card) = 2 * a := by
  simp only [Fintype.card_sum, Fintype.card_coe, Fintype.card_fin, S.ambient_tip_count]
  omega

assert_no_sorry FirstBatch.district_inside_ambient
assert_no_sorry FirstBatch.zeroCost_image
assert_no_sorry local_zeroCost_mem
assert_no_sorry globalDeleted_card
assert_no_sorry globalDeleted_subset
assert_no_sorry new_phase_density
assert_no_sorry unused_region
assert_no_sorry exterior_neighbours
assert_no_sorry start_old_or_new
assert_no_sorry finish_district
assert_no_sorry length_pos
assert_no_sorry path_count
#print axioms new_phase_density
end MixedBatch
end HadwigerConstant.History
