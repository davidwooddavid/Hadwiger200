import HadwigerConstant.Graph.Linkedness
import HadwigerConstant.Paths.Maps

/-! Injective graph maps preserve every endpoint and complete support of
a linkage. This lifts the linkage in J-S0 back to J in Lemma8.8. -/

set_option autoImplicit false
namespace HadwigerConstant.Graph
universe u v w
variable {V : Type u} {W : Type v} {I : Type w}
variable {G : SimpleGraph V} {H : SimpleGraph W} {ends : I → Bool → V}

/-- Each end lies on its own path, for any linkage index type. -/
lemma Linkage.end_mem_indexed (Q : Linkage G ends) (i : I) (b : Bool) :
    ends i b ∈ (Q.path i).vertices := by
  cases b
  · rw [← Q.start_eq]; exact (Q.path i).start_mem
  · rw [← Q.finish_eq]; exact (Q.path i).finish_mem

/-- Lift all linkage paths by one injective graph map. -/
def Linkage.mapInjective (Q : Linkage G ends) (f : G →g H) (hf : Function.Injective f) :
    Linkage H (fun i b => f (ends i b)) where
  path i := (Q.path i).mapInjective f hf
  start_eq i := congrArg f (Q.start_eq i)
  finish_eq i := congrArg f (Q.finish_eq i)
  disjoint := by
    intro i j hij
    rw [Paths.GraphPath.vertices_mapInjective, Paths.GraphPath.vertices_mapInjective]
    apply Set.disjoint_left.mpr
    rintro x ⟨a, ha, hax⟩ ⟨b, hb, hbx⟩
    have heq : a = b := hf (hax.trans hbx.symm)
    exact Set.disjoint_left.mp (Q.disjoint hij) ha (heq.symm ▸ hb)

/-- The lifted linkage retains exactly the image of each original support. -/
lemma Linkage.vertices_mapInjective (Q : Linkage G ends) (f : G →g H) (hf : Function.Injective f) (i : I) :
    ((Q.mapInjective f hf).path i).vertices = f '' (Q.path i).vertices :=
  Paths.GraphPath.vertices_mapInjective (Q.path i) f hf

end HadwigerConstant.Graph
