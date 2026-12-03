import HadwigerConstant.ReedSeymour.ArmSeparation
import HadwigerConstant.ReedSeymour.ShortestChordless
import HadwigerConstant.ReedSeymour.InducedConnector

/-!
# Joining the two actual shortest arms by their cycle edge

The disjoint arms, their unique possible cross edge and their unique
end-set contacts produce the induced connector used in the source
odd-cycle contradiction. Its length is the sum of the arm lengths plus1.
-/

set_option autoImplicit false
namespace HadwigerConstant.ReedSeymour
open Paths
open scoped Classical
universe u
variable {V : Type u} {G : SimpleGraph V} {U A A' B : Set V}

noncomputable def joinArms (p q : GraphPath G) (hPQ : Disjoint p.vertices q.vertices)
    (hEdge : G.Adj p.finish q.finish) : GraphPath G where
  start := p.start
  finish := q.start
  walk := p.walk.append (.cons hEdge q.walk.reverse)
  simple := by
    apply SimpleGraph.Walk.IsPath.mk'
    simp only [SimpleGraph.Walk.support_append, SimpleGraph.Walk.support_cons,
      List.tail_cons, SimpleGraph.Walk.support_reverse, List.nodup_append]
    refine ⟨p.simple.support_nodup, ?_, ?_⟩
    · simpa only [SimpleGraph.Walk.support_reverse] using q.simple.reverse.support_nodup
    · intro x hx y hy he
      subst y
      apply Set.disjoint_left.mp hPQ hx
      change x ∈ q.walk.support
      simpa only [List.mem_reverse] using hy

theorem joinArms_vertices (p q : GraphPath G) (hPQ : Disjoint p.vertices q.vertices)
    (hEdge : G.Adj p.finish q.finish) : (joinArms p q hPQ hEdge).vertices = p.vertices ∪ q.vertices := by
  ext x
  simp only [GraphPath.vertices, joinArms, SimpleGraph.Walk.support_append,
    SimpleGraph.Walk.support_cons, List.tail_cons, List.mem_append,
    SimpleGraph.Walk.support_reverse, List.mem_reverse, Set.mem_union, Set.mem_setOf_eq]

theorem joinArms_length (p q : GraphPath G) (hPQ : Disjoint p.vertices q.vertices)
    (hEdge : G.Adj p.finish q.finish) : (joinArms p q hPQ hEdge).length = p.length + q.length + 1 := by
  simp only [GraphPath.length, joinArms, SimpleGraph.Walk.length_append,
    SimpleGraph.Walk.length_cons, SimpleGraph.Walk.length_reverse]
  omega

theorem joinArms_chordless {p q : GraphPath G}
    (hp : IsShortestSetPath (U := U) (A := A) (B := B) p)
    (hq : IsShortestSetPath (U := U) (A := A') (B := B) q)
    (hsepP : SeparatesSet G U A B p.finish) (hsepQ : SeparatesSet G U A' B q.finish)
    (hne : p.finish ≠ q.finish) (hPQ : Disjoint p.vertices q.vertices)
    (hEdge : G.Adj p.finish q.finish) : (joinArms p q hPQ hEdge).walk.IsChordless := by
  apply SimpleGraph.Walk.isChordless_iff_forall_mem_edges.mpr
  intro x y hx hy hxy
  have hxU : x ∈ p.vertices ∪ q.vertices := (joinArms_vertices p q hPQ hEdge) ▸ hx
  have hyU : y ∈ p.vertices ∪ q.vertices := (joinArms_vertices p q hPQ hEdge) ▸ hy
  change s(x,y) ∈ (p.walk.append (.cons hEdge q.walk.reverse)).edges
  simp only [SimpleGraph.Walk.edges_append, SimpleGraph.Walk.edges_cons,
    List.mem_append, List.mem_cons, SimpleGraph.Walk.edges_reverse, List.mem_reverse]
  rcases hxU with hxp | hxq <;> rcases hyU with hyp | hyq
  · exact Or.inl (hp.chordless.mem_edges hxp hyp hxy)
  · have hxE := shortest_arms_cross_edge_at_finish hp hq hsepP hne hxp hyq hxy
    have hyE := shortest_arms_cross_edge_at_finish hq hp hsepQ hne.symm hyq hxp hxy.symm
    exact Or.inr (Or.inl (by rw [hxE, hyE]))
  · have hyE := shortest_arms_cross_edge_at_finish hp hq hsepP hne hyp hxq hxy.symm
    have hxE := shortest_arms_cross_edge_at_finish hq hp hsepQ hne.symm hxq hyp hxy
    exact Or.inr (Or.inl (by rw [hxE, hyE, Sym2.eq_swap]))
  · exact Or.inr (Or.inr (hq.chordless.mem_edges hxq hyq hxy))

theorem joinArms_connector {X NA NB : Finset V} {p q : GraphPath G}
    (hp : IsShortestSetPath (U := U) (A := (NA : Set V)) (B := B) p)
    (hq : IsShortestSetPath (U := U) (A := (NB : Set V)) (B := B) q)
    (hUX : U ⊆ (X : Set V))
    (hsepP : SeparatesSet G U (NA : Set V) B p.finish)
    (hsepQ : SeparatesSet G U (NB : Set V) B q.finish)
    (hne : p.finish ≠ q.finish) (hPQ : Disjoint p.vertices q.vertices)
    (hEdge : G.Adj p.finish q.finish) :
    IsInducedConnector G X NA NB (joinArms p q hPQ hEdge) := by
  refine ⟨?_, hp.1, hq.1, ?_, ?_, joinArms_chordless hp hq hsepP hsepQ hne hPQ hEdge⟩
  · rw [joinArms_vertices]
    exact Set.union_subset (hp.2.2.1.trans hUX) (hq.2.2.1.trans hUX)
  · intro x hx hxN
    rw [joinArms_vertices] at hx
    rcases hx with hx | hx
    · exact hp.start_unique x hx hxN
    · exact (shortest_other_arm_avoids_startset hp hq hsepP hne hx hxN).elim
  · intro x hx hxN
    rw [joinArms_vertices] at hx
    rcases hx with hx | hx
    · exact (shortest_other_arm_avoids_startset hq hp hsepQ hne.symm hx hxN).elim
    · exact hq.start_unique x hx hxN

end HadwigerConstant.ReedSeymour
