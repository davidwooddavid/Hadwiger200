import HadwigerConstant.Separation.InitialSystem

/-!
# Saving the initial minimum system with its actual endpoint set

The fixed set is empty. All one-vertex paths stay in the saved family,
and their omitted tails are already handled by the history theorem.
The old minimum to H remains minimum to its actual endpoints in H.
-/

set_option autoImplicit false
namespace HadwigerConstant.Separation.MinimumInitialSystem
open Graph History Paths
open scoped Classical
universe u
variable {V : Type u} [Fintype V] {G : SimpleGraph V} {a : ℕ} {H : Finset V} {roots : Fin a → V}
variable (Q : MinimumInitialSystem G H roots)

noncomputable def initialBatch : InitialBatch G Q.state := by
  let A := (((∅ : Finset V) : Set V)ᶜ)
  let T := liftFinset A (Q.tips \ ∅)
  have hFinish (i : Fin a) : (Q.system.path i).finish ∈ (T : Set A) := by
    apply (mem_liftFinset A (Q.tips \ ∅) _).mpr
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩, by simp⟩
  have hTH : (T : Set A) ⊆ (liftFinset A H : Set A) := by
    intro v hv
    apply (mem_liftFinset A H v).mpr
    exact Q.tips_subset_region (Finset.mem_sdiff.mp ((mem_liftFinset A (Q.tips \ ∅) v).mp hv)).1
  let P := Q.system.restrictFinish (T : Set A) hFinish
  have hP : P.IsMinimum := Q.minimum.restrictFinish Q.system (T : Set A) hFinish hTH
  have hcard : (Q.tips \ ∅).card = a := by rw [Finset.sdiff_empty, Q.tips_card]
  let e : Fin (Q.tips \ ∅).card ≃ Fin a := finCongr hcard
  let P₀ := P.reindex e
  have hP₀ : P₀.IsMinimum := hP.reindex P e
  refine
    { fixed := ∅
      fixed_subset := Finset.empty_subset _
      starts := Set.range roots
      system := P₀
      minimum := hP₀
      footprint_eq := ?_ }
  change Q.footprint = ∅ ∪ MinCost.systemVertices (liftSystem G A P₀)
  rw [Finset.empty_union]
  ext v
  simp only [footprint, MinCost.mem_systemVertices, PathSystem.vertices, Set.mem_setOf_eq]
  constructor
  · rintro ⟨i, hi⟩
    change v ∈ (liftPath G A (Q.system.path i)).vertices at hi
    refine ⟨e.symm i, ?_⟩
    change v ∈ (liftPath G A (Q.system.path (e (e.symm i)))).vertices
    simpa only [Equiv.apply_symm_apply] using hi
  · rintro ⟨i, hi⟩
    exact ⟨e i, hi⟩

assert_no_sorry initialBatch
#print axioms initialBatch
end HadwigerConstant.Separation.MinimumInitialSystem
