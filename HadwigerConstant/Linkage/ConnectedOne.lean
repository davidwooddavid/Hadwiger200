import HadwigerConstant.Graph.ThomasWollanInput

/-! # The exact k=1 Thomas--Wollan domain -/

set_option autoImplicit false
namespace HadwigerConstant.Linkage.ThomasWollan
open Graph Paths
universe u
variable {V : Type u} [Fintype V] {G : SimpleGraph V}

/-- A connected graph of order at least two is1-linked. -/
theorem linked_one (hG : G.Connected) (horder : 2 ≤ Fintype.card V) : Linked G 1 := by
  refine ⟨by simpa using horder, ?_⟩
  intro ends _
  obtain ⟨w⟩ := hG.preconnected (ends 0 false) (ends 0 true)
  let p := GraphPath.ofWalk w
  refine ⟨⟨fun _ => p, ?_, ?_, ?_⟩⟩
  · intro i
    have hi : i = 0 := Subsingleton.elim _ _
    subst i
    rfl
  · intro i
    have hi : i = 0 := Subsingleton.elim _ _
    subst i
    rfl
  · intro i j hij
    exact (hij (Subsingleton.elim _ _)).elim

/-- The k=1 case of the exact shared TW input, with no density assumption needed. -/
theorem thomas_wollan_one (hG : VertexConnected G 2) : Linked G 1 :=
  linked_one (hG.connected G (by norm_num)) (by have h := hG.1; omega)

end HadwigerConstant.Linkage.ThomasWollan
