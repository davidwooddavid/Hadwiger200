import HadwigerConstant.Recursion.Result
import HadwigerConstant.NorinPostle.Result
import HadwigerConstant.Deletion.SmallGraphVerified
import HadwigerConstant.NorinSteiner.RootedCliqueBridge
import HadwigerConstant.NorinSteiner.ThomasWollanBridge
import HadwigerConstant.CriticalConnectivity.Main
import HadwigerConstant.WoodExtremal.Result

/-!
# Recursive weaving with every cited external theorem discharged

The only remaining interface is the manuscript's own massed-rooted
result8.8, restricted to the clique-plus-matching targets that separation
uses. All cited external statements are actual checked theorems here.
-/
set_option autoImplicit false
namespace HadwigerConstant.Recursion
open Graph Arithmetic.RootedTargetParameters
universe u

theorem recursive_weaving_of_massed_target
    (hTarget : ∀ t : ℕ, Real.exp 740 ≤ (t : ℝ) →
      MassedRootedTargetStatement.{u} (cliqueMatchingTarget (smallCliqueSize t) t)
        (smallCliqueSize t+2*t) ((52/5 : ℝ)*t))
    (listCase : Bool) (a : ℕ) : WeavingAt.{u} listCase a :=
  recursive_weaving Deletion.norinPostle_verified Deletion.smallGraphChoosable_verified
    woodExtremal_verified NorinSteiner.rootCliqueStatement
    CriticalConnectivity.criticalConnectivityStatement NorinSteiner.thomasWollanStatement
    hTarget listCase a

assert_no_sorry recursive_weaving_of_massed_target
#print axioms recursive_weaving_of_massed_target
end HadwigerConstant.Recursion
