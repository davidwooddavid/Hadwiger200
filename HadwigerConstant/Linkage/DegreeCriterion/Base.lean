import HadwigerConstant.Arithmetic.DegreeLinkedBounds
import HadwigerConstant.Graph.ComponentDegrees
import HadwigerConstant.Linkage.ConnectedOne

/-! # The actual one-pair induction base of the KKY degree criterion -/
set_option autoImplicit false
namespace HadwigerConstant.Linkage.DegreeCriterion
open Graph
open scoped Classical
universe u
variable {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V)

lemma connected_of_order_le_twice_minDegree_add_one [Nonempty V]
    (horder : Fintype.card V ≤ 2 * G.minDegree + 1) : G.Connected := by
  refine ⟨?_⟩
  intro u v
  by_contra huv
  let C := G.connectedComponentMk u
  let D := G.connectedComponentMk v
  have hCD : C ≠ D := fun he => huv (SimpleGraph.ConnectedComponent.exact he)
  have hC := Graph.component_order_lower G C G.minDegree (fun w => G.minDegree_le_degree w)
  have hD := Graph.component_order_lower G D G.minDegree (fun w => G.minDegree_le_degree w)
  have hsum := Graph.two_component_orders G C D hCD
  omega

lemma one_pair (h : Arithmetic.DegreeLinked.Condition (Fintype.card V) 1 G.minDegree) :
    Graph.Linked G 1 := by
  have hn : 0 < Fintype.card V := by have := h.1; omega
  letI : Nonempty V := Fintype.card_pos_iff.mp hn
  have hconnected := connected_of_order_le_twice_minDegree_add_one G (Arithmetic.DegreeLinked.one_pair_order h)
  exact ThomasWollan.linked_one hconnected (by have := h.1; omega)

end HadwigerConstant.Linkage.DegreeCriterion
