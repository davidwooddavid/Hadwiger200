import HadwigerConstant.NorinSteiner.LinkednessBridge
import HadwigerConstant.NorinSteiner.Vendor.WoodTweaking.TWDMain
import HadwigerConstant.Graph.ThomasWollanInput

/-! # The exact five-kn-edge Thomas--Wollan input

The upstream proof retains Thomas--Wollan's five/ten core, the massed-pair
minimality argument, and the exact KKY thresholds. The adapters below
only identify edge counts, vertex connectivity, and prescribed path data.
-/
set_option autoImplicit false
namespace HadwigerConstant.NorinSteiner
open Graph
open scoped Classical
universe u
variable {V : Type u} [Fintype V] (G : SimpleGraph V)

lemma upstream_edgeCount_eq : HadwigerLean.edgeCount G = Graph.edgeCount G := by
  classical
  exact HadwigerLean.edgeCount_eq_card_edgeFinset G

lemma upstream_vertexConnected {k : ℕ} (h : Graph.VertexConnected G k) :
    HadwigerLean.VertexConnected G k := by
  refine ⟨h.1, fun U hU => ?_⟩
  exact h.2 U hU

/-- Paper pre:tw is proved with its exact constant and actual linkage
convention, including the nonvacuous order requirement. -/
theorem thomasWollanStatement : Graph.ThomasWollanStatement.{u} := by
  classical
  intro V _ _ G k hk hconn hdense
  apply linked_of_kLinked (Nat.le_of_lt hconn.1)
  apply HadwigerConstant.twDensity_holds V G k hk (upstream_vertexConnected G hconn)
  rw [upstream_edgeCount_eq]
  exact_mod_cast hdense

end HadwigerConstant.NorinSteiner
