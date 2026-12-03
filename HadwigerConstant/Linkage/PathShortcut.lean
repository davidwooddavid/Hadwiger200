import HadwigerConstant.Paths.Geodesic

/-! # The literal two-edge shortening used by TW partial linkages -/

set_option autoImplicit false
namespace HadwigerConstant.Linkage.ThomasWollan
open Graph Paths
universe u
variable {V : Type u} {G : SimpleGraph V}

/-- Replacing a subpath of at least three edges by two actual edges
strictly shortens it while retaining both named endpoints. -/
theorem shorter_two_edge_route (p : GraphPath G) (v : V) (a b : ℕ)
    (ha : a ≤ p.length) (hb : b ≤ p.length) (hgap : a + 3 ≤ b)
    (hva : G.Adj v (p.walk.getVert a)) (hvb : G.Adj v (p.walk.getVert b)) :
    ∃ q : GraphPath G, q.start = p.start ∧ q.finish = p.finish ∧ q.length < p.length ∧
      q.vertices ⊆ p.vertices ∪ {v} := by
  change a ≤ p.walk.length at ha
  change b ≤ p.walk.length at hb
  let w : G.Walk p.start p.finish :=
    (p.walk.take a).append (.cons hva.symm (.cons hvb (p.walk.drop b)))
  have htake : ∀ x ∈ (p.walk.take a).support, x ∈ p.vertices :=
    fun _ hx => (p.walk.isSubwalk_take a).support_subset hx
  have hdrop : ∀ x ∈ (p.walk.drop b).support, x ∈ p.vertices :=
    fun _ hx => (p.walk.isSubwalk_drop b).support_subset hx
  have hw : w.length < p.walk.length := by
    have hlen : w.length = a + 2 + (p.walk.length - b) := by
      simp only [w, SimpleGraph.Walk.length_append, SimpleGraph.Walk.length_cons,
        SimpleGraph.Walk.take_length, SimpleGraph.Walk.drop_length, Nat.min_eq_left ha]
      omega
    rw [hlen]
    change a + 2 + (p.walk.length - b) < p.walk.length
    omega
  refine ⟨GraphPath.ofWalk w, rfl, rfl, (GraphPath.ofWalk_length_le w).trans_lt hw, ?_⟩
  intro x hx
  have hs := GraphPath.ofWalk_vertices_subset w hx
  change x ∈ w.support at hs
  simp only [w, SimpleGraph.Walk.mem_support_append_iff,
    SimpleGraph.Walk.support_cons, List.mem_cons] at hs
  rcases hs with hs | hs | rfl | hs
  · exact Or.inl (htake x hs)
  · subst x
    exact Or.inl (htake _ (p.walk.take a).end_mem_support)
  · exact Or.inr rfl
  · exact Or.inl (hdrop x hs)

end HadwigerConstant.Linkage.ThomasWollan
