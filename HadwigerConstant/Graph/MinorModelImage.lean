import HadwigerConstant.Graph.MinorTransport

/-! Actual branch images under an injective graph map, used to return the
small induced clique model to the original host in Lemma8.8. -/

set_option autoImplicit false
namespace HadwigerConstant.Graph
universe u v w
variable {V : Type u} {W : Type v} {I : Type w}
variable {G : SimpleGraph V} {H : SimpleGraph W} {F : SimpleGraph I}

/-- Map each complete original branch to its injective image. -/
def MinorModel.mapInjective (M : MinorModel G F) (f : G →g H) (hf : Function.Injective f) :
    MinorModel H F := (MinorModel.ofInjectiveHom f hf).comp M

/-- The actual new branch is exactly the image of the old branch. -/
lemma MinorModel.branch_mapInjective (M : MinorModel G F) (f : G →g H)
    (hf : Function.Injective f) (i : I) :
    (M.mapInjective f hf).branch i = f '' M.branch i := by
  ext x
  simp only [mapInjective, MinorModel.comp, MinorModel.expand,
    MinorModel.ofInjectiveHom, Set.mem_setOf_eq, Set.mem_singleton_iff, Set.mem_image]
  aesop

end HadwigerConstant.Graph
