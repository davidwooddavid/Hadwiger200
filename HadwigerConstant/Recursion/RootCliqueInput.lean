import HadwigerConstant.Graph.RootedComplete
import HadwigerConstant.Graph.VertexConnectivity

/-! # The exact cited rooted-clique theorem used before recursive separation -/

set_option autoImplicit false
namespace HadwigerConstant.Recursion
open Graph
universe u

/-- Paper pre:rootclique, Kawarabayashi's rooted K_a theorem from an
unrooted K_(2a) minor in an a-connected host. This interface is discharged by
`NorinSteiner.rootCliqueStatement` and introduces no axiom. -/
def RootCliqueStatement : Prop :=
  ∀ (V : Type u) [Fintype V] [DecidableEq V] (G : SimpleGraph V) (a : ℕ),
    1 ≤ a → VertexConnected G a → HasCliqueMinor G (2*a) → RootedComplete G (Fin a)

end HadwigerConstant.Recursion
