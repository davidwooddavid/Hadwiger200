import HadwigerConstant.Wollan.SmallMassedTarget
import HadwigerConstant.WoodExtremal.Result
import HadwigerConstant.Graph.DistrictWoven

/-!
# Unconditional Lemmas8.8 and8.9

Wood's exact extremal theorem discharges the final cited input of the
two-case neighbourhood proof. The resulting massed-target theorem is
then the precise input used by the district-wovenness construction.
-/

set_option autoImplicit false
namespace HadwigerConstant.Wollan
open Graph Arithmetic.RootedTargetParameters
universe u

/-- The complete massed clique-and-matching theorem8.8. -/
theorem small_massed_target_verified (t : ℕ) (hlarge : Real.exp 740 ≤ (t : ℝ)) :
    MassedRootedTargetStatement.{u} (cliqueMatchingTarget (smallCliqueSize t) t)
      (smallCliqueSize t + 2 * t) ((52 / 5 : ℝ) * t) :=
  small_massed_target woodExtremal_verified t hlarge

end HadwigerConstant.Wollan
namespace HadwigerConstant.Graph
open Arithmetic.RootedTargetParameters
universe u

/-- The complete district-wovenness lemma8.9, with no remaining input. -/
theorem district_woven_verified (t : ℕ) (hlarge : Real.exp 740 ≤ (t : ℝ))
    {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (hG : VertexConnected G ⌈(201 / 100 : ℝ) * t⌉₊)
    (hedges : (52 / 5 : ℝ) * t * Fintype.card V ≤ (edgeCount G : ℝ))
    (s q : ℕ) (hs : 1 ≤ s) (hss : s ≤ smallCliqueSize t) (hqt : q ≤ t) :
    Woven G s q :=
  district_woven_of_massed_target t hlarge (Wollan.small_massed_target_verified t hlarge)
    G hG hedges s q hs hss hqt

end HadwigerConstant.Graph
