import HadwigerConstant.Paths.WeightedShortcut

/-! # The literal walk replacing one internal path vertex in a TW flip -/

set_option autoImplicit false
namespace HadwigerConstant.Linkage.ThomasWollan
open Graph Paths
universe u
variable {V : Type u} {G : SimpleGraph V}

/-- Keep the old prefix/suffix and use the two actual edges through v. -/
def flipWalk (p : GraphPath G) (v : V) (a : ℕ)
    (hleft : G.Adj v (p.walk.getVert a)) (hright : G.Adj v (p.walk.getVert (a + 2))) :
    G.Walk p.start p.finish :=
  (p.walk.take a).append (.cons hleft.symm (.cons hright (p.walk.drop (a + 2))))

lemma flipWalk_length (p : GraphPath G) (v : V) (a : ℕ)
    (ha : a + 2 ≤ p.length) (hleft hright) : (flipWalk p v a hleft hright).length = p.length := by
  change a + 2 ≤ p.walk.length at ha
  have ha' : a ≤ p.walk.length := by omega
  simp only [flipWalk, SimpleGraph.Walk.length_append, SimpleGraph.Walk.length_cons,
    SimpleGraph.Walk.take_length, SimpleGraph.Walk.drop_length, Nat.min_eq_left ha']
  change a + (p.walk.length - (a + 2) + 1 + 1) = p.walk.length
  omega

lemma flipWalk_support_subset (p : GraphPath G) (v : V) (a : ℕ) (hleft hright) :
    ∀ x ∈ (flipWalk p v a hleft hright).support, x ∈ p.vertices ∪ {v} := by
  intro x hx
  simp only [flipWalk, SimpleGraph.Walk.mem_support_append_iff,
    SimpleGraph.Walk.support_cons, List.mem_cons] at hx
  rcases hx with hx | hx | rfl | hx
  · exact Or.inl ((p.walk.isSubwalk_take a).support_subset hx)
  · subst x
    exact Or.inl ((p.walk.isSubwalk_take a).support_subset (p.walk.take a).end_mem_support)
  · exact Or.inr rfl
  · exact Or.inl ((p.walk.isSubwalk_drop (a + 2)).support_subset hx)

lemma flipWalk_omits_middle (p : GraphPath G) (v : V) (hv : v ∉ p.vertices) (a : ℕ)
    (ha : a + 2 ≤ p.length) (hleft hright) :
    p.walk.getVert (a + 1) ∉ (flipWalk p v a hleft hright).support := by
  intro hx
  simp only [flipWalk, SimpleGraph.Walk.mem_support_append_iff,
    SimpleGraph.Walk.support_cons, List.mem_cons] at hx
  rcases hx with hx | hx | hx | hx
  · exact p.getVert_not_mem_take (by omega) (by omega) hx
  · have heq := p.simple.getVert_injOn (show a + 1 ≤ p.walk.length by change a + 2 ≤ p.walk.length at ha; omega)
      (show a ≤ p.walk.length by change a + 2 ≤ p.walk.length at ha; omega) hx
    omega
  · exact hv (hx ▸ p.walk.getVert_mem_support (a + 1))
  · exact p.getVert_not_mem_drop (by omega) ha hx

lemma flipWalk_new_mem (p : GraphPath G) (v : V) (a : ℕ) (hleft hright) :
    v ∈ (flipWalk p v a hleft hright).support := by
  simp only [flipWalk, SimpleGraph.Walk.mem_support_append_iff,
    SimpleGraph.Walk.support_cons, List.mem_cons]
  tauto

end HadwigerConstant.Linkage.ThomasWollan
