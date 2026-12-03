import HadwigerConstant.Separation.MixedSystem

/-!
# Retaining the native labels on the actual mixed paths

The minimum-weight system is indexed by old tips and a finite family of
new starts. This file renames those same paths by the current model
labels. All contact and support facts follow from the saved system.
-/

set_option autoImplicit false
namespace HadwigerConstant.Separation
open Graph History Paths Paths.RelativeAugmentation
open scoped Classical
universe u
variable {V : Type u} [Fintype V] {G : SimpleGraph V} {t a : ℕ}

structure RoundPathData (G : SimpleGraph V) (F J : Finset V) (tips : Fin a → V) where
  path : (Fin a × Bool) → GraphPath G
  start_old : ∀ i, (path (i, false)).start = tips i
  disjoint : Pairwise fun i j => Disjoint (path i).vertices (path j).vertices
  finish_mem : ∀ i, (path i).finish ∈ J
  finish_only : ∀ i v, v ∈ (path i).vertices → v ∈ J → v = (path i).finish
  old_contact : ∀ i b v, v ∈ (path (i, b)).vertices → v ∈ F → b = false ∧ v = tips i

end HadwigerConstant.Separation

namespace HadwigerConstant.History.MixedBatch
open Graph Paths Paths.RelativeAugmentation Separation
open scoped Classical
universe u
variable {V : Type u} [Fintype V] {G : SimpleGraph V} {t a : ℕ}
variable {S : FootprintState V a} {B : FirstBatch G t S} (M : History.MixedBatch B)

noncomputable def tipLiftEquiv (_M : History.MixedBatch B) : S.tips ≃ liftFinset (ambient S.footprint S.tips) S.tips where
  toFun x := ⟨⟨x.val, tips_in_ambient _ _ x.property⟩, (mem_liftFinset _ _ _).mpr x.property⟩
  invFun x := ⟨x.val.val, (mem_liftFinset _ _ x.val).mp x.property⟩
  left_inv _ := Subtype.ext rfl
  right_inv _ := Subtype.ext (Subtype.ext rfl)

noncomputable def oldIndex (M : History.MixedBatch B) (e : Fin a ≃ S.tips) := e.trans (M.tipLiftEquiv)
noncomputable def newIndex (_M : History.MixedBatch B) : Fin a ≃ Fin (liftFinset (ambient S.footprint S.tips) S.tips).card :=
  finCongr S.ambient_tip_count.symm

noncomputable def nativeIndex (M : History.MixedBatch B) (e : Fin a ≃ S.tips) :
    (Fin a × Bool) → (liftFinset (ambient S.footprint S.tips) S.tips ⊕
      Fin (liftFinset (ambient S.footprint S.tips) S.tips).card) :=
  fun x => if x.2 then .inr (M.newIndex x.1) else .inl (M.oldIndex e x.1)

lemma nativeIndex_injective (e : Fin a ≃ S.tips) : Function.Injective (M.nativeIndex e) := by
  rintro ⟨i, b⟩ ⟨j, c⟩ h
  cases b <;> cases c <;> simp only [nativeIndex, Bool.false_eq_true, if_false, if_true] at h
  · exact Prod.ext ((M.oldIndex e).injective (Sum.inl.inj h)) rfl
  · cases h
  · cases h
  · exact Prod.ext (M.newIndex.injective (Sum.inr.inj h)) rfl

noncomputable def labelledPaths (e : Fin a ≃ S.tips) :
    RoundPathData G S.footprint B.district (fun i => (e i).val) where
  path x := liftPath G (ambient S.footprint S.tips) (M.system.path (M.nativeIndex e x))
  start_old i := congrArg (fun x : ambient S.footprint S.tips => x.val)
    (M.system.start_Z (M.oldIndex e i))
  disjoint := by
    intro i j hij
    rw [liftPath_vertices, liftPath_vertices]
    apply Set.disjoint_left.mpr
    rintro v ⟨x, hx, hxv⟩ ⟨y, hy, hyv⟩
    have hxy : x = y := Subtype.ext (hxv.trans hyv.symm)
    exact Set.disjoint_left.mp (M.system.disjoint (fun h => hij (M.nativeIndex_injective e h)))
      hx (hxy ▸ hy)
  finish_mem x := (mem_liftFinset _ _ _).mp (M.system.finish_T _)
  finish_only x v hv hvJ := by
    rw [liftPath_vertices] at hv
    obtain ⟨w, hw, rfl⟩ := hv
    exact congrArg (fun x : ambient S.footprint S.tips => x.val)
      (M.system.T_only_finish _ w hw ((mem_liftFinset _ _ _).mpr hvJ))
  old_contact i b v hv hvF := by
    rw [liftPath_vertices] at hv
    obtain ⟨w, hw, rfl⟩ := hv
    have hwW := (mem_liftFinset _ _ w).mpr (ambient_old_is_tip _ _ w.property hvF)
    have he := M.system.Z_only_start _ w hw hwW
    cases b with
    | false =>
        exact ⟨rfl, congrArg (fun x : ambient S.footprint S.tips => x.val)
          (he.trans (M.system.start_Z _))⟩
    | true =>
        have hwC : w.val ∈ M.region := (mem_liftFinset _ _ _).mp (he ▸ M.system.start_C _)
        exact (Finset.disjoint_left.mp M.region_disjoint hwC (Finset.mem_union_left _ hvF)).elim

theorem labelled_path_in_system (e : Fin a ≃ S.tips) (x : Fin a × Bool) :
    ((M.labelledPaths e).path x).vertices ⊆ M.globalSystem.vertices := by
  intro v hv
  change v ∈ (liftPath G (ambient S.footprint S.tips) (M.system.path (M.nativeIndex e x))).vertices at hv
  rw [liftPath_vertices] at hv
  obtain ⟨w, hw, rfl⟩ := hv
  rw [M.globalSystem_vertices]
  exact ⟨w, ⟨M.nativeIndex e x, hw⟩, rfl⟩

theorem labelled_new_start_region (e : Fin a ≃ S.tips) (i : Fin a) :
    ((M.labelledPaths e).path (i, true)).start ∈ M.region :=
  (mem_liftFinset _ _ _).mp (M.system.start_C _)

theorem labelled_new_starts_tips (e : Fin a ≃ S.tips) :
    (Finset.univ.image fun i : Fin a => ((M.labelledPaths e).path (i, true)).start) = M.globalTips := by
  ext v
  simp only [Finset.mem_image, Finset.mem_univ, true_and, MixedBatch.globalTips, newTips]
  constructor
  · rintro ⟨i, rfl⟩
    exact ⟨(M.system.path (.inr (M.newIndex i))).start, ⟨M.newIndex i, rfl⟩, rfl⟩
  · rintro ⟨w, ⟨j, rfl⟩, rfl⟩
    refine ⟨M.newIndex.symm j, ?_⟩
    simp only [labelledPaths, nativeIndex, if_true, Equiv.apply_symm_apply]
    rfl

assert_no_sorry tipLiftEquiv
assert_no_sorry nativeIndex_injective
assert_no_sorry labelledPaths
assert_no_sorry labelled_path_in_system
assert_no_sorry labelled_new_start_region
assert_no_sorry labelled_new_starts_tips
#print axioms labelledPaths
end HadwigerConstant.History.MixedBatch
