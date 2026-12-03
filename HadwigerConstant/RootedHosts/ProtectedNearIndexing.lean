import HadwigerConstant.RootedHosts.ProtectedNearPaths
import HadwigerConstant.Paths.ConnectedPacking

/-! # The original root names and the actual separator endpoint permutation -/

set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace HadwigerConstant.RootedHosts
open Graph History Paths
open scoped Classical
universe u
variable {V : Type u} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
variable {k ell Δ : ℕ} {roots : Fin k → V}

/-- These are the paths used in the manuscript's far-side output lift.
Their internal vertices avoid B, including when a root is itself in B
and therefore has a one-vertex path. -/
theorem InputFamily.exists_indexed_near_paths (C : InputFamily G roots ell)
    (hC : C.Hypotheses Δ) (T : Separation G) (R : SeparatorRoots T k)
    (hRoots : rootSet roots ⊆ T.left)
    (hAvoid : Δ < (Finset.univ.filter fun i => Disjoint (C.set i) T.left).card) :
    ∃ (path : Fin k → GraphPath G) (π : Fin k ≃ Fin k),
      (∀ i, (path i).start = roots i) ∧
      (∀ i, (path i).finish = (R.root (π i)).val) ∧
      (∀ i v, v ∈ (path i).vertices → v ∈ T.right → v = (path i).finish) ∧
      Pairwise (fun i j => Disjoint (path i).vertices (path j).vertices) := by
  obtain ⟨Q, hQ⟩ := C.exists_near_paths hC T hRoots hAvoid
  let A : Set V := (T.left : Set V)
  let P := liftSystem G A Q
  have hStart (i : Fin k) : ∃ j, roots j = (P.path i).start :=
    (mem_rootSet roots _).mp ((mem_liftFinset _ _ _).mp (Q.start_mem i))
  let s (i : Fin k) : Fin k := (hStart i).choose
  have hs (i : Fin k) : roots (s i) = (P.path i).start := (hStart i).choose_spec
  have hsInj : Function.Injective s := by
    intro i j hij
    exact system_start_injective P ((hs i).symm.trans ((congrArg roots hij).trans (hs j)))
  let e := Equiv.ofBijective s ⟨hsInj, Finite.surjective_of_injective hsInj⟩
  let path (i : Fin k) := P.path (e.symm i)
  have hstart (i : Fin k) : (path i).start = roots i := by
    have h := hs (e.symm i)
    change roots (e (e.symm i)) = (path i).start at h
    simpa only [Equiv.apply_symm_apply] using h.symm
  have hSep (i : Fin k) : (path i).finish ∈ T.separator :=
    (mem_liftFinset _ _ _).mp (Q.finish_mem (e.symm i))
  let endpoint (i : Fin k) : (T.right : Set V) :=
    ⟨(path i).finish, (Finset.mem_inter.mp (hSep i)).2⟩
  have hEndRoot (i : Fin k) : endpoint i ∈ rootSet R.root := by
    rw [R.rootSet_eq]
    exact (mem_liftFinset _ _ _).mpr (hSep i)
  let f (i : Fin k) : Fin k := ((mem_rootSet R.root _).mp (hEndRoot i)).choose
  have hf (i : Fin k) : R.root (f i) = endpoint i :=
    ((mem_rootSet R.root _).mp (hEndRoot i)).choose_spec
  have hfInj : Function.Injective f := by
    intro i j hij
    apply e.symm.injective
    apply system_finish_injective P
    exact (congrArg (fun v : (T.right : Set V) => v.val) (hf i)).symm.trans
      ((congrArg (fun l => (R.root l).val) hij).trans
        (congrArg (fun v : (T.right : Set V) => v.val) (hf j)))
  let π := Equiv.ofBijective f ⟨hfInj, Finite.surjective_of_injective hfInj⟩
  refine ⟨path, π, hstart, ?_, ?_, ?_⟩
  · intro i
    exact (congrArg (fun v : (T.right : Set V) => v.val) (hf i)).symm
  · intro i v hv hvB
    change v ∈ (liftPath G A (Q.path (e.symm i))).vertices at hv
    rw [liftPath_vertices] at hv
    obtain ⟨w, hw, rfl⟩ := hv
    have hwSep : w ∈ liftFinset A T.separator :=
      (mem_liftFinset _ _ _).mpr (Finset.mem_inter.mpr ⟨w.property, hvB⟩)
    exact congrArg (fun x : A => x.val) (hQ.finish_unique Q (e.symm i) w hw hwSep)
  · intro i j hij
    exact P.disjoint (fun h => hij (e.symm.injective h))

assert_no_sorry InputFamily.exists_indexed_near_paths
#print axioms InputFamily.exists_indexed_near_paths
end HadwigerConstant.RootedHosts
