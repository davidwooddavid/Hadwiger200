import HadwigerConstant.Wollan.ContainedTargets
import HadwigerConstant.Graph.MassedExtraction

/-!
# Exact rigidity for an arbitrary fixed target

This is the H-rigid far-side property in Wollan's structural theorem.
The separator is an actual finite root set of the induced far side.
-/

set_option autoImplicit false
namespace HadwigerConstant.Wollan
open Graph
open scoped Classical
universe u v
variable {V : Type u} {W : Type v} [Fintype V] [DecidableEq V]
  {G : SimpleGraph V} (F : SimpleGraph W)

def Rigid (T : Separation G) : Prop :=
  TargetGood (G.induce (T.right : Set V))
    (T.separator.subtype (fun v => v ∈ (T.right : Set V))) F

theorem Rigid.within {T : Separation G} (h : Rigid F T) :
    TargetGoodWithin G (T.right : Set V) T.separator F :=
  targetGoodWithin_of_induced (fun _ hx => (Finset.mem_inter.mp hx).2) h

theorem rigid_of_within {T : Separation G}
    (h : TargetGoodWithin G (T.right : Set V) T.separator F) : Rigid F T :=
  targetGood_induced_of_within (fun _ hx => (Finset.mem_inter.mp hx).2) h

end HadwigerConstant.Wollan
