import HadwigerConstant.Separation.Stage
import HadwigerConstant.Paths.Reindex
import HadwigerConstant.Paths.ConnectedPacking

/-!
# Minimum initial root-to-region systems

Every prescribed root is used. A root that already lies in the initial
region is represented by its one-vertex path. All paths are retained in
the history's initial system, with empty fixed set. Restricting the
minimum system to its actual finish set preserves minimum length.
-/

set_option autoImplicit false
namespace HadwigerConstant.Separation
open Graph History Paths
open scoped Classical
universe u
variable {V : Type u} [Fintype V] {G : SimpleGraph V} {a : ℕ}

structure MinimumInitialSystem (G : SimpleGraph V) (H : Finset V) (roots : Fin a → V) where
  system : PathSystem (G.induce (((∅ : Finset V) : Set V)ᶜ))
    {v : ↥(((∅ : Finset V) : Set V)ᶜ) | v.val ∈ Set.range roots}
    (liftFinset (((∅ : Finset V) : Set V)ᶜ) H : Set ↥(((∅ : Finset V) : Set V)ᶜ)) a
  minimum : system.IsMinimum

namespace MinimumInitialSystem
variable {H : Finset V} {roots : Fin a → V} (Q : MinimumInitialSystem G H roots)

noncomputable def global := liftSystem G (((∅ : Finset V) : Set V)ᶜ) Q.system
noncomputable def footprint : Finset V := MinCost.systemVertices Q.global
noncomputable def tips : Finset V := Finset.univ.image (fun i => (Q.global.path i).finish)

omit [Fintype V] in
theorem tips_card : Q.tips.card = a := by
  rw [tips, Finset.card_image_of_injective _ (system_finish_injective Q.global), Finset.card_univ, Fintype.card_fin]

omit [Fintype V] in
theorem tips_subset_region : Q.tips ⊆ H := by
  intro v hv
  obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hv
  exact (mem_liftFinset _ _ _).mp (Q.system.finish_mem i)

theorem tips_subset_footprint : Q.tips ⊆ Q.footprint := by
  intro v hv
  obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hv
  exact (MinCost.mem_systemVertices Q.global _).mpr ⟨i, (Q.global.path i).finish_mem⟩

noncomputable def state : FootprintState V a where
  footprint := Q.footprint
  tips := Q.tips
  tips_subset := Q.tips_subset_footprint
  tips_card := Q.tips_card

theorem region_intersection : H ∩ Q.footprint = Q.tips := by
  ext v
  constructor
  · intro hv
    obtain ⟨hvH, hvF⟩ := Finset.mem_inter.mp hv
    obtain ⟨i, hi⟩ := (MinCost.mem_systemVertices Q.global v).mp hvF
    change v ∈ (liftPath G (((∅ : Finset V) : Set V)ᶜ) (Q.system.path i)).vertices at hi
    rw [liftPath_vertices] at hi
    obtain ⟨w, hw, rfl⟩ := hi
    have he := Q.minimum.finish_unique Q.system i w hw ((mem_liftFinset _ _ w).mpr hvH)
    apply Finset.mem_image.mpr
    refine ⟨i, Finset.mem_univ _, ?_⟩
    exact congrArg Subtype.val he.symm
  · intro hv
    exact Finset.mem_inter.mpr ⟨Q.tips_subset_region hv, Q.tips_subset_footprint hv⟩

noncomputable def startLabel (i : Fin a) : Fin a := Classical.choose (Q.system.start_mem i)

omit [Fintype V] in
theorem startLabel_spec (i : Fin a) : (Q.global.path i).start = roots (Q.startLabel i) :=
  (Classical.choose_spec (Q.system.start_mem i)).symm

omit [Fintype V] in
theorem startLabel_injective : Function.Injective Q.startLabel := by
  intro i j hij
  apply system_start_injective Q.global
  exact (Q.startLabel_spec i).trans ((congrArg roots hij).trans (Q.startLabel_spec j).symm)

/-- Every original root occurs as exactly one start, because there are
exactly a disjoint paths and a root labels. -/
noncomputable def rootIndex : Equiv.Perm (Fin a) :=
  (Equiv.ofBijective Q.startLabel ⟨Q.startLabel_injective,
    Finite.surjective_of_injective Q.startLabel_injective⟩).symm

omit [Fintype V] in
/-- The selected path starts at the prescribed root with that exact label. -/
theorem rootIndex_start (i : Fin a) : (Q.global.path (Q.rootIndex i)).start = roots i := by
  have he : Q.startLabel (Q.rootIndex i) = i := Q.rootIndex.symm_apply_apply i
  exact (Q.startLabel_spec _).trans (congrArg roots he)

noncomputable def tipEquiv : Fin a ≃ Q.state.tips := by
  let f : Fin a → Q.state.tips := fun i => ⟨(Q.global.path (Q.rootIndex i)).finish,
    Finset.mem_image.mpr ⟨Q.rootIndex i, Finset.mem_univ _, rfl⟩⟩
  have hf : Function.Injective f := by
    intro i j hij
    apply (Q.rootIndex).injective
    exact system_finish_injective Q.global (congrArg (fun x : Q.state.tips => x.val) hij)
  have hs : Function.Surjective f := by
    intro v
    obtain ⟨i, _, hi⟩ := Finset.mem_image.mp v.property
    exact ⟨(Q.rootIndex).symm i, Subtype.ext (by simpa only [f, Equiv.apply_symm_apply] using hi)⟩
  exact Equiv.ofBijective f ⟨hf, hs⟩

noncomputable def model : MinorModel G (⊥ : SimpleGraph (Fin a)) where
  branch i := (Q.global.path (Q.rootIndex i)).vertices
  connected i := (Q.global.path (Q.rootIndex i)).connected_vertices
  disjoint := fun _ _ hij => Q.global.disjoint (fun h => hij ((Q.rootIndex).injective h))
  adjacent := by intro i j hij; exact hij.elim

omit [Fintype V] in
theorem model_roots : (Q.model).RootedAt roots := by
  intro i
  change roots i ∈ (Q.global.path (Q.rootIndex i)).vertices
  rw [← Q.rootIndex_start i]
  exact (Q.global.path _).start_mem

theorem model_tips :
    (Q.model).RootedAt (fun i => (Q.tipEquiv i).val) :=
  fun _ => (Q.global.path _).finish_mem

theorem model_within (i : Fin a) :
    (Q.model).branch i ⊆ (Q.state.footprint : Set V) := by
  intro v hv
  exact (MinCost.mem_systemVertices Q.global v).mpr ⟨Q.rootIndex i, hv⟩

assert_no_sorry tips_card
assert_no_sorry tips_subset_region
assert_no_sorry tips_subset_footprint
assert_no_sorry region_intersection
assert_no_sorry startLabel_spec
assert_no_sorry startLabel_injective
assert_no_sorry rootIndex
assert_no_sorry rootIndex_start
assert_no_sorry tipEquiv
assert_no_sorry model_roots
assert_no_sorry model_tips
assert_no_sorry model_within
#print axioms rootIndex_start
end MinimumInitialSystem
end HadwigerConstant.Separation
