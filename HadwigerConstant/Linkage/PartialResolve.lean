import HadwigerConstant.Linkage.PartialAugment

/-! # Adding an actual bounded external connector to a partial linkage -/

set_option autoImplicit false
namespace HadwigerConstant.Linkage.ThomasWollan.Partial
open Graph Paths
open scoped Classical
universe u
variable {V : Type u} [DecidableEq V] {G : SimpleGraph V} {k bound : ℕ}
variable {ends : Fin k → Bool → V} {L : Partial G ends bound}

noncomputable def resolve (L : Partial G ends bound) (i : Fin k) (q : GraphPath G)
    (hs : q.start = ends i false) (ht : q.finish = ends i true) (hlen : q.length ≤ bound)
    (havoid : ∀ j, j ≠ i → Disjoint q.walk.support.toFinset (L.branch j)) : Partial G ends bound where
  route := Function.update L.route i (some q)
  start := by
    intro j p hp
    by_cases hj : j = i
    · subst j
      have heq : q = p := Option.some.inj (by simpa only [Function.update_self] using hp)
      exact heq ▸ hs
    · exact L.start j p (by simpa only [Function.update_of_ne hj] using hp)
  finish := by
    intro j p hp
    by_cases hj : j = i
    · subst j
      have heq : q = p := Option.some.inj (by simpa only [Function.update_self] using hp)
      exact heq ▸ ht
    · exact L.finish j p (by simpa only [Function.update_of_ne hj] using hp)
  length := by
    intro j p hp
    by_cases hj : j = i
    · subst j
      have heq : q = p := Option.some.inj (by simpa only [Function.update_self] using hp)
      exact heq ▸ hlen
    · exact L.length j p (by simpa only [Function.update_of_ne hj] using hp)
  disjoint := by
    intro j l hjl
    by_cases hj : j = i
    · subst j
      simpa only [Function.update_self, Function.update_of_ne hjl.symm, branch, routeSupport] using havoid l hjl.symm
    · by_cases hl : l = i
      · subst l
        simpa only [Function.update_self, Function.update_of_ne hj, branch, routeSupport] using (havoid j hj).symm
      · simpa only [Function.update_of_ne hj, Function.update_of_ne hl] using L.disjoint hjl

lemma resolve_resolvedCount (L : Partial G ends bound) (i : Fin k) (hi : L.route i = none)
    (q : GraphPath G) (hs : q.start = ends i false) (ht : q.finish = ends i true) (hlen : q.length ≤ bound)
    (havoid : ∀ j, j ≠ i → Disjoint q.walk.support.toFinset (L.branch j)) :
    (L.resolve i q hs ht hlen havoid).resolvedCount = L.resolvedCount + 1 := by
  have heq : (L.resolve i q hs ht hlen havoid).resolved = insert i L.resolved := by
    ext j
    by_cases hj : j = i
    · subst j; simp [resolved, resolve]
    · simp [resolved, resolve, hj]
  have hnot : i ∉ L.resolved := by simp [resolved, hi]
  change (L.resolve i q hs ht hlen havoid).resolved.card = L.resolved.card + 1
  rw [heq, Finset.card_insert_of_notMem hnot]

/-- Minimum partial linkages forbid every bounded connector whose
internal vertices avoid the old linkage, allowing any number of new vertices. -/
theorem IsMinimum.no_external_walk (hL : L.IsMinimum) (i : Fin k) (hi : L.route i = none)
    (w : G.Walk (ends i false) (ends i true)) (hlen : w.length ≤ bound)
    (hclean : ∀ x ∈ w.support, x ∈ L.vertices → x = ends i false ∨ x = ends i true) : False := by
  let q := GraphPath.ofWalk w
  have havoid : ∀ j, j ≠ i → Disjoint q.walk.support.toFinset (L.branch j) := by
    intro j hji
    apply Finset.disjoint_left.mpr
    intro x hxq hxj
    have hxw : x ∈ w.support := GraphPath.ofWalk_vertices_subset w (List.mem_toFinset.mp hxq)
    have hxL : x ∈ L.vertices := Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _, hxj⟩
    rcases hclean x hxw hxL with h | h
    · exact Finset.disjoint_left.mp (L.disjoint hji.symm) (h ▸ L.endpoint_mem_branch i false) hxj
    · exact Finset.disjoint_left.mp (L.disjoint hji.symm) (h ▸ L.endpoint_mem_branch i true) hxj
  have hqlen : q.length ≤ bound := (GraphPath.ofWalk_length_le w).trans hlen
  have hmax := hL.1 (L.resolve i q rfl rfl hqlen havoid)
  rw [L.resolve_resolvedCount i hi q rfl rfl hqlen havoid] at hmax
  omega

end HadwigerConstant.Linkage.ThomasWollan.Partial
