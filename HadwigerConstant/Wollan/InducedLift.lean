import HadwigerConstant.Wollan.ModelLift

/-!
# Returning a nested side model to the original vertex names

Wollan's strict rigidity and contraction arguments extract induced far
sides. This adapter preserves their actual allowed side and root image.
-/

set_option autoImplicit false
namespace HadwigerConstant.Wollan
open Graph
open scoped Classical
universe u v
variable {V : Type u} {W : Type v} [DecidableEq V]
  {G : SimpleGraph V} {F : SimpleGraph W}

theorem targetGoodWithin_lift_induced {A : Set V} [DecidablePred (· ∈ A)]
    {B : Set A} {X : Finset A} (h : TargetGoodWithin (G.induce A) B X F) :
    TargetGoodWithin G (Subtype.val '' B) (X.image Subtype.val) F := by
  let f : G.induce A →g G := { toFun := Subtype.val, map_rel' := fun h => h }
  let M := MinorModel.ofInjectiveHom f Subtype.val_injective
  let e : A ↪ V := Function.Embedding.subtype (fun x => x ∈ A)
  have hr : M.RootedAt e := fun _ => Set.mem_singleton _
  have hlift := h.lift_model M e hr
  have he : M.expand B = Subtype.val '' B := by
    ext v
    simp only [M, MinorModel.expand, MinorModel.ofInjectiveHom,
      Set.mem_setOf_eq, Set.mem_singleton_iff, Set.mem_image]
    aesop
  have hroot : X.image e = X.image Subtype.val := by
    ext v
    simp only [Finset.mem_image]
    rfl
  rw [he, hroot] at hlift
  exact hlift

end HadwigerConstant.Wollan
