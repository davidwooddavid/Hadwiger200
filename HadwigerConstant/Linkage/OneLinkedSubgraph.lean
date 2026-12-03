import HadwigerConstant.Linkage.TenKLinkedSubgraph
import HadwigerConstant.Linkage.ConnectedOne

/-! # The literal k=1 domain of Thomas--Wollan Theorem1.6 -/
set_option autoImplicit false
namespace HadwigerConstant.Linkage.ThomasWollan
open Graph Paths
open scoped Classical
universe u
variable {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V)

/-- A positive minimum degree supplies an actual induced edge, which
is1-linked in the standard distinct-terminal convention. -/
theorem one_linked_induced_of_minDegree (hdegree : 1 ≤ G.minDegree) :
    ∃ A : Finset V, Linked (G.induce (A : Set V)) 1 := by
  cases isEmpty_or_nonempty V
  · have hz : G.minDegree = 0 := by simp
    omega
  · let v : V := Classical.choice inferInstance
    have hdv := hdegree.trans (G.minDegree_le_degree v)
    have hn : (G.neighborFinset v).Nonempty := Finset.card_pos.mp (by
      rw [G.card_neighborFinset_eq_degree]
      omega)
    obtain ⟨u, hu⟩ := hn
    have hadj : G.Adj v u := (G.mem_neighborFinset _ _).mp hu
    let A : Finset V := {v, u}
    have hc : (G.induce (A : Set V)).Connected := by
      change (G.induce (({v, u} : Finset V) : Set V)).Connected
      rw [Finset.coe_pair]
      exact SimpleGraph.induce_pair_connected_of_adj hadj
    have hcard : 2 ≤ Fintype.card (A : Set V) := by
      rw [Districts.Mader.card_induced_finset]
      change 2 ≤ ({v, u} : Finset V).card
      rw [Finset.card_pair hadj.ne]
    exact ⟨A, linked_one hc hcard⟩

/-- The entire domain k≥1 of source Theorem1.6. Only the precise external
Theorem4.1 remains explicit, and the k=1 case uses an actual induced edge. -/
theorem ten_k_linked_subgraph_all (hcriterion : DegreeLinkedStatement.{u})
    (k : ℕ) (hk : 1 ≤ k) (horder : Fintype.card V ≤ 10 * k) (hdegree : 5 * k ≤ G.minDegree) :
    ∃ A : Finset V, Linked (G.induce (A : Set V)) k := by
  by_cases hk1 : k = 1
  · subst k
    exact one_linked_induced_of_minDegree G (by omega)
  · exact ten_k_linked_subgraph_of_minDegree G hcriterion k (by omega) horder hdegree

end HadwigerConstant.Linkage.ThomasWollan
