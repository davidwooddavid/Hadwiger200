import HadwigerConstant.History.Ambient

/-!
# One actual first-system step of a history

The data here are precisely the preceding footprint, current tips,
chosen small district and a minimum system in the induced ambient
graph. The saved vertex set, old contacts, exact tip coverage and
first-phase density are derived from those data.
-/

set_option autoImplicit false
namespace HadwigerConstant.History
open Graph Paths
open scoped Classical
universe u
variable {V : Type u}

structure FootprintState (V : Type u) (a : ℕ) where
  footprint : Finset V
  tips : Finset V
  tips_subset : tips ⊆ footprint
  tips_card : tips.card = a

theorem FootprintState.ambient_tip_count {a : ℕ} (S : FootprintState V a) :
    (liftFinset (ambient S.footprint S.tips) S.tips).card = a :=
  (liftFinset_card _ _ (tips_in_ambient _ _)).trans S.tips_card

structure FirstBatch (G : SimpleGraph V) (t : ℕ) {a : ℕ} (S : FootprintState V a) where
  district : Finset V
  district_disjoint : Disjoint district S.footprint
  district_size : (district.card : ℝ) ≤ (t : ℝ) ^ (53 / 50 : ℝ)
  system : PathSystem (G.induce (ambient S.footprint S.tips))
    (liftFinset (ambient S.footprint S.tips) S.tips : Set (ambient S.footprint S.tips))
    (liftFinset (ambient S.footprint S.tips) district : Set (ambient S.footprint S.tips))
    (liftFinset (ambient S.footprint S.tips) S.tips).card
  minimum : system.IsMinimum

namespace FirstBatch
variable {G : SimpleGraph V} {t a : ℕ} {S : FootprintState V a} (B : FirstBatch G t S)

noncomputable def globalSystem := liftSystem G (ambient S.footprint S.tips) B.system

theorem start_tip (i : Fin (liftFinset (ambient S.footprint S.tips) S.tips).card) :
    (B.globalSystem.path i).start ∈ S.tips :=
  (mem_liftFinset _ _ _).mp (B.system.start_mem i)

theorem finish_district (i : Fin (liftFinset (ambient S.footprint S.tips) S.tips).card) :
    (B.globalSystem.path i).finish ∈ B.district :=
  (mem_liftFinset _ _ _).mp (B.system.finish_mem i)

theorem length_pos (i : Fin (liftFinset (ambient S.footprint S.tips) S.tips).card) :
    0 < (B.globalSystem.path i).length := by
  have hdisj : Disjoint (S.tips : Set V) (B.district : Set V) := by
    have h := B.district_disjoint.symm.mono_left S.tips_subset
    simpa using h
  exact path_length_pos_of_disjoint_ends _ hdisj (B.start_tip i) (B.finish_district i)

theorem old_contact (i : Fin (liftFinset (ambient S.footprint S.tips) S.tips).card)
    (v : V) (hv : v ∈ (B.globalSystem.path i).vertices) (hvF : v ∈ S.footprint) :
    v = (B.globalSystem.path i).start :=
  first_path_old_contact G S.footprint S.tips B.district B.system B.minimum i v hv hvF

theorem covers_tips : (S.tips : Set V) ⊆ B.globalSystem.vertices :=
  first_system_covers_tips G S.footprint S.tips B.district B.system
    (liftFinset_card _ _ (tips_in_ambient _ _))

theorem new_phase_on_path (i : Fin (liftFinset (ambient S.footprint S.tips) S.tips).card) :
    (B.globalSystem.path i).vertices \ (S.footprint : Set V) =
      (afterStart (B.globalSystem.path i)).vertices :=
  first_path_new_phase G _ (B.length_pos i) S.footprint (S.tips_subset (B.start_tip i)) (B.old_contact i)

variable [Fintype V]

noncomputable def zeroCost : Finset V := B.district ∪ MinCost.systemVertices B.globalSystem
noncomputable def minusFootprint : Finset V := S.footprint ∪ B.zeroCost

theorem tips_in_zeroCost : S.tips ⊆ B.zeroCost := by
  intro v hv
  exact Finset.mem_union_right _ ((MinCost.mem_systemVertices B.globalSystem v).mpr (B.covers_tips hv))

theorem mixed_new_phase_identity (P : Set V) (hP : P ⊆ ambient S.footprint S.tips) :
    P \ (B.minusFootprint : Set V) = P \ (B.zeroCost : Set V) := by
  simpa only [minusFootprint, Finset.coe_union] using
    mixed_new_phase S.footprint S.tips P B.zeroCost hP B.tips_in_zeroCost

theorem density (ha : 1 ≤ a) (U : Set V) (hU : U ⊆ B.globalSystem.vertices) :
    (edgeCount (G.induce U) : ℝ) ≤ (3 * (a : ℝ) / 2) * Fintype.card U := by
  have hq : 1 ≤ (liftFinset (ambient S.footprint S.tips) S.tips).card := by rw [S.ambient_tip_count]; exact ha
  have hbound := minimum_lifted_density G (ambient S.footprint S.tips) B.system B.minimum hq U hU
  rw [S.ambient_tip_count] at hbound
  nlinarith [show (0 : ℝ) ≤ Fintype.card U from Nat.cast_nonneg _]

omit [Fintype V] in
theorem exterior_neighbours (v : V) (hvA : v ∈ ambient S.footprint S.tips)
    (hout : v ∉ B.globalSystem.vertices)
    (i : Fin (liftFinset (ambient S.footprint S.tips) S.tips).card) :
    ((B.globalSystem.path i).neighborsOn v).card ≤ 3 :=
  minimum_lifted_neighbors G (ambient S.footprint S.tips) B.system B.minimum v hvA hout i

assert_no_sorry FootprintState.ambient_tip_count
assert_no_sorry start_tip
assert_no_sorry finish_district
assert_no_sorry length_pos
assert_no_sorry old_contact
assert_no_sorry covers_tips
assert_no_sorry new_phase_on_path
assert_no_sorry tips_in_zeroCost
assert_no_sorry mixed_new_phase_identity
assert_no_sorry density
assert_no_sorry exterior_neighbours
#print axioms density
end FirstBatch
end HadwigerConstant.History
