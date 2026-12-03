import HadwigerConstant.WoodExtremal.Vendor.Basic
import HadwigerConstant.Graph.MinorModel

/-! # Actual generic models from the supplied source minor definition -/

namespace HadwigerConstant.BollobasThomason
open Graph
noncomputable section
universe u v
variable {V : Type u} {W : Type v} {G : SimpleGraph V} {H : SimpleGraph W}

/-- Retain exactly the source branch sets, using its proved equivalence
between internal connectivity and connected induced subgraphs. -/
def woodModelToMinorModel (M : KtMinor45.Model H G) : MinorModel G H where
  branch := M.X
  connected w := (KtMinor45.connected_induce_iff _).mpr ⟨M.nonempty w, M.conn w⟩
  disjoint := fun i j hij => M.disjoint i j hij
  adjacent := M.adj

def woodMinorToMinorModel (h : KtMinor45.IsMinor H G) : MinorModel G H :=
  woodModelToMinorModel (Classical.choice h)

end
end HadwigerConstant.BollobasThomason
