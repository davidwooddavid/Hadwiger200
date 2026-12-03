import HadwigerConstant.NorinSteiner.Vendor.Graph.RootedCliqueMinor.Dichotomy
import HadwigerConstant.Recursion.RootCliqueInput

/-!
# Exact Kawarabayashi rooted-clique theorem from the checked primary source

The upstream proof is the complete separator/torso/edge-contraction
induction. This bridge retains every actual branch set and original root.
Only the two model record conventions differ.
-/

set_option autoImplicit false
namespace HadwigerConstant.NorinSteiner
open Graph
universe u

/-- The exact cited pre:rootclique statement is proved. No host, model
or target-rooting certificate remains an assumed input to this theorem. -/
theorem rootCliqueStatement : Recursion.RootCliqueStatement.{u} := by
  classical
  intro V _ _ G a _ha hG hMinor roots hRoots
  have hConnected : HadwigerLean.VertexConnected G a := ⟨hG.1, fun U hU => hG.2 U hU⟩
  obtain ⟨M⟩ := hMinor
  have hUpMinor : HadwigerLean.HasCliqueMinor G (2*a) :=
    ⟨{ branch := M.branch
       connected := M.connected
       disjoint := M.disjoint
       adjacent := by
         intro i j hij
         exact M.adjacent i j (by simpa using hij) }⟩
  obtain ⟨N⟩ := HadwigerLean.rootedCliqueMinor_of_connected_cliqueMinor hConnected hUpMinor roots hRoots
  refine ⟨
    { branch := N.branch
      connected := N.connected
      disjoint := N.disjoint
      adjacent := ?_ }, N.root_mem⟩
  intro i j hij
  exact N.adjacent (by simpa using hij)

assert_no_sorry rootCliqueStatement
#print axioms rootCliqueStatement
end HadwigerConstant.NorinSteiner
