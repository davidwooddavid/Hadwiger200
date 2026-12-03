import HadwigerConstant.Graph.Linkedness
import HadwigerConstant.Graph.VertexConnectivity
import HadwigerConstant.Graph.Density

/-!
# The exact Thomas--Wollan linkage input

The paper uses this theorem for junctions and rooted wovenness. This
file names its precise finite-graph statement as a pending proposition.
It introduces no axiom and does not assert that the statement is proved.
-/

set_option autoImplicit false
namespace HadwigerConstant.Graph

open scoped Classical
universe u

/-- Paper pre:tw, with the actual prescribed-pair linkage convention. -/
def ThomasWollanStatement : Prop :=
  ∀ (V : Type u) [Fintype V] [DecidableEq V] (G : SimpleGraph V) (l : ℕ),
    1 ≤ l → VertexConnected G (2 * l) →
    5 * l * Fintype.card V ≤ edgeCount G → Linked G l

end HadwigerConstant.Graph
