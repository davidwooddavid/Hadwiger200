import HadwigerConstant.Paths.ShortestWalkLevels

/-!
# A shortest connector through a connected outside graph

Two prescribed vertices that each have an outside neighbour can be
joined through the actual connected outside induced graph. Taking a
shortest path in the induced graph with only these two extra vertices
retains exactly the endpoint and outside restrictions used in Section4.
-/

set_option autoImplicit false

namespace HadwigerConstant.Paths

open scoped Classical

universe u
variable {V : Type u} {G : SimpleGraph V}

theorem exists_shortest_outside_connector (C : Finset V) (x y : V)
    (hconn : (G.induce {v | v ∉ C}).Connected)
    (hx : ∃ a, a ∉ C ∧ G.Adj x a) (hy : ∃ b, b ∉ C ∧ G.Adj y b) :
    ∃ p : GraphPath (G.induce ({v | v ∉ C} ∪ {x, y})),
      p.start.val = x ∧ p.finish.val = y ∧
        p.length = (G.induce ({v | v ∉ C} ∪ {x, y})).dist p.start p.finish := by
  let allowed : Set V := {v | v ∉ C} ∪ {x, y}
  let H := G.induce allowed
  let X : allowed := ⟨x, Or.inr (by simp)⟩
  let Y : allowed := ⟨y, Or.inr (by simp)⟩
  obtain ⟨a, ha, hxa⟩ := hx
  obtain ⟨b, hb, hyb⟩ := hy
  let A : {v | v ∉ C} := ⟨a, ha⟩
  let B : {v | v ∉ C} := ⟨b, hb⟩
  let f : G.induce {v | v ∉ C} →g H := {
    toFun := fun z => ⟨z.val, Or.inl z.property⟩
    map_rel' := fun h => h }
  obtain ⟨middle⟩ := hconn.preconnected A B
  let full : H.Walk X Y := SimpleGraph.Walk.cons
    (show H.Adj X (f A) from hxa)
    ((middle.map f).append (SimpleGraph.Walk.cons (show H.Adj (f B) Y from hyb.symm) .nil))
  obtain ⟨p, hp, hdist⟩ := full.reachable.exists_path_of_dist
  exact ⟨⟨X, Y, p, hp⟩, rfl, rfl, hdist⟩

assert_no_sorry exists_shortest_outside_connector
#print axioms exists_shortest_outside_connector

end HadwigerConstant.Paths
