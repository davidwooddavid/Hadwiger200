import HadwigerConstant.Wollan.ContainedTargets

/-!
# Lifting every partial target model through a rooted minor

Wollan's minimal-pair reductions contract a nonroot vertex and then lift
the prescribed rooted target back through the actual contraction model.
This file preserves each original root name during that composition.
-/

set_option autoImplicit false
namespace HadwigerConstant.Wollan
open Graph
open scoped Classical
universe u v w
variable {V : Type u} {U : Type v} {W : Type w}
  [DecidableEq V] [DecidableEq U]
  {G : SimpleGraph V} {H : SimpleGraph U} {F : SimpleGraph W}

noncomputable def imageRootEquiv (X : Finset U) (e : U ↪ V) : X ≃ X.image e :=
  Equiv.ofBijective (fun x => ⟨e x.val, Finset.mem_image.mpr ⟨x.val, x.property, rfl⟩⟩)
    ⟨by
      intro x y he
      exact Subtype.ext (e.injective (congrArg Subtype.val he)), by
      intro y
      obtain ⟨x, hx, he⟩ := Finset.mem_image.mp y.property
      exact ⟨⟨x, hx⟩, Subtype.ext he⟩⟩

@[simp] theorem imageRootEquiv_apply (X : Finset U) (e : U ↪ V) (x : X) :
    (imageRootEquiv X e x).val = e x.val := rfl

theorem imageRootEquiv_symm_val (X : Finset U) (e : U ↪ V) (y : X.image e) :
    e ((imageRootEquiv X e).symm y).val = y.val := by
  exact congrArg Subtype.val ((imageRootEquiv X e).apply_symm_apply y)

/-- The actual rooted composition retains all assigned target labels. -/
theorem TargetGood.lift_model {X : Finset U} (h : TargetGood H X F)
    (M : MinorModel G H) (e : U ↪ V) (hM : M.RootedAt e) :
    TargetGood G (X.image e) F := by
  intro pi
  let E := imageRootEquiv X e
  let pi' := E.toEmbedding.trans pi
  obtain ⟨N, hN⟩ := h pi'
  let P := M.comp N
  have hP : P.RootedAt (fun x : X => e x.val) :=
    M.comp_rootedAt N hN (fun x => hM x.val)
  refine ⟨{
    branch y := P.branch (E.symm y)
    connected y := P.connected (E.symm y)
    disjoint := fun _ _ hne => P.disjoint (fun he => hne (E.symm.injective he))
    adjacent := ?_ }, ?_⟩
  · intro i j hij
    apply P.adjacent (E.symm i) (E.symm j)
    change F.Adj (pi (E (E.symm i))) (pi (E (E.symm j)))
    simpa only [SimpleGraph.comap_adj, E.apply_symm_apply] using hij
  · intro y
    have hy := hP (E.symm y)
    simpa only [E, imageRootEquiv_symm_val] using hy

/-- The lifted model stays in the explicit union of allowed branches. -/
theorem TargetGoodWithin.lift_model {X : Finset U} {A : Set U}
    (h : TargetGoodWithin H A X F) (M : MinorModel G H)
    (e : U ↪ V) (hM : M.RootedAt e) :
    TargetGoodWithin G (M.expand A) (X.image e) F := by
  intro pi
  let E := imageRootEquiv X e
  let pi' := E.toEmbedding.trans pi
  obtain ⟨N, hN, hA⟩ := h pi'
  let P := M.comp N
  have hP : P.RootedAt (fun x : X => e x.val) :=
    M.comp_rootedAt N hN (fun x => hM x.val)
  refine ⟨{
    branch y := P.branch (E.symm y)
    connected y := P.connected (E.symm y)
    disjoint := fun _ _ hne => P.disjoint (fun he => hne (E.symm.injective he))
    adjacent := ?_ }, ?_, ?_⟩
  · intro i j hij
    apply P.adjacent (E.symm i) (E.symm j)
    change F.Adj (pi (E (E.symm i))) (pi (E (E.symm j)))
    simpa only [SimpleGraph.comap_adj, E.apply_symm_apply] using hij
  · intro y
    have hy := hP (E.symm y)
    simpa only [E, imageRootEquiv_symm_val] using hy
  · intro y x hx
    obtain ⟨i, hi, hxi⟩ := hx
    exact ⟨i, hA (E.symm y) hi, hxi⟩

end HadwigerConstant.Wollan
