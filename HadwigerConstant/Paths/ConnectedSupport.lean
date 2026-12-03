import HadwigerConstant.Paths.Maps

/-!
# A path inside a specified connected induced subgraph

Lemma8.7 extracts each nontrivial pair path from the union of its two
adjacent matching branches. This helper retains the actual endpoints
and proves containment in that union.
-/

set_option autoImplicit false
namespace HadwigerConstant.Paths
universe u
variable {V : Type u} {G : SimpleGraph V}

/-- Connected induced supports contain an actual simple path between
any two of their vertices. -/
theorem exists_path_within {S : Set V} (hS : (G.induce S).Connected)
    {a b : V} (ha : a ∈ S) (hb : b ∈ S) :
    ∃ p : GraphPath G, p.start = a ∧ p.finish = b ∧ p.vertices ⊆ S := by
  classical
  obtain ⟨w⟩ := hS.preconnected ⟨a, ha⟩ ⟨b, hb⟩
  let f : G.induce S →g G := { toFun := Subtype.val, map_rel' := fun h => h }
  let p := (GraphPath.ofWalk w).mapInjective f Subtype.val_injective
  refine ⟨p, rfl, rfl, ?_⟩
  intro v hv
  change v ∈ ((GraphPath.ofWalk w).mapInjective f Subtype.val_injective).vertices at hv
  rw [GraphPath.vertices_mapInjective] at hv
  obtain ⟨x, _, rfl⟩ := hv
  exact x.property

end HadwigerConstant.Paths
