import HadwigerConstant.Linkage.PartialResolve
import HadwigerConstant.Linkage.PartialNeighbours

/-! # General actual route replacement and chordlessness of minimum routes -/

set_option autoImplicit false
namespace HadwigerConstant.Linkage.ThomasWollan.Partial
open Graph Paths
open scoped Classical
universe u
variable {V : Type u} [DecidableEq V] {G : SimpleGraph V} {k bound : ℕ}
variable {ends : Fin k → Bool → V} {L : Partial G ends bound}

lemma resolve_branch_self (L : Partial G ends bound) (i : Fin k) (q : GraphPath G)
    (hs : q.start = ends i false) (ht : q.finish = ends i true) (hlen : q.length ≤ bound)
    (havoid : ∀ j, j ≠ i → Disjoint q.walk.support.toFinset (L.branch j)) :
    (L.resolve i q hs ht hlen havoid).branch i = q.walk.support.toFinset := by
  simp only [branch, resolve, Function.update_self, routeSupport]

lemma resolve_branch_other (L : Partial G ends bound) (i j : Fin k) (hji : j ≠ i) (q : GraphPath G)
    (hs : q.start = ends i false) (ht : q.finish = ends i true) (hlen : q.length ≤ bound)
    (havoid : ∀ j, j ≠ i → Disjoint q.walk.support.toFinset (L.branch j)) :
    (L.resolve i q hs ht hlen havoid).branch j = L.branch j := by
  simp only [branch, resolve, Function.update_of_ne hji]

lemma resolve_resolvedCount_of_some (L : Partial G ends bound) (i : Fin k) {p : GraphPath G}
    (hp : L.route i = some p) (q : GraphPath G)
    (hs : q.start = ends i false) (ht : q.finish = ends i true) (hlen : q.length ≤ bound)
    (havoid : ∀ j, j ≠ i → Disjoint q.walk.support.toFinset (L.branch j)) :
    (L.resolve i q hs ht hlen havoid).resolvedCount = L.resolvedCount := by
  have heq : (L.resolve i q hs ht hlen havoid).resolved = L.resolved := by
    ext j
    by_cases hji : j = i
    · subst j; simp [resolved, resolve, hp]
    · simp [resolved, resolve, hji]
  exact congrArg Finset.card heq

lemma resolve_order_identity (L : Partial G ends bound) (i : Fin k) (q : GraphPath G)
    (hs : q.start = ends i false) (ht : q.finish = ends i true) (hlen : q.length ≤ bound)
    (havoid : ∀ j, j ≠ i → Disjoint q.walk.support.toFinset (L.branch j)) :
    (L.resolve i q hs ht hlen havoid).order + (L.branch i).card = L.order + q.walk.support.toFinset.card := by
  let K := L.resolve i q hs ht hlen havoid
  have ho := Finset.sum_erase_add (Finset.univ : Finset (Fin k)) (fun j => (L.branch j).card) (Finset.mem_univ i)
  have hn := Finset.sum_erase_add (Finset.univ : Finset (Fin k)) (fun j => (K.branch j).card) (Finset.mem_univ i)
  have he : (∑ j ∈ (Finset.univ : Finset (Fin k)).erase i, (K.branch j).card) =
      ∑ j ∈ (Finset.univ : Finset (Fin k)).erase i, (L.branch j).card := by
    apply Finset.sum_congr rfl
    intro j hj
    rw [resolve_branch_other L i j (Finset.mem_erase.mp hj).1]
  rw [he, resolve_branch_self] at hn
  rw [← L.order_eq_sum] at ho
  rw [← K.order_eq_sum] at hn
  change K.order + (L.branch i).card = L.order + q.walk.support.toFinset.card
  omega

lemma IsMinimum.no_shorter_route (hL : L.IsMinimum) (i : Fin k) (p : GraphPath G)
    (hp : L.route i = some p) (q : GraphPath G)
    (hs : q.start = ends i false) (ht : q.finish = ends i true) (hlen : q.length ≤ bound)
    (havoid : ∀ j, j ≠ i → Disjoint q.walk.support.toFinset (L.branch j)) : p.length ≤ q.length := by
  let K := L.resolve i q hs ht hlen havoid
  have hres : K.resolvedCount = L.resolvedCount := resolve_resolvedCount_of_some L i hp q hs ht hlen havoid
  have hmin := hL.2 K hres
  have hcount := resolve_order_identity L i q hs ht hlen havoid
  rw [branch_some i p hp, List.toFinset_card_of_nodup p.simple.support_nodup,
    List.toFinset_card_of_nodup q.simple.support_nodup, SimpleGraph.Walk.length_support,
    SimpleGraph.Walk.length_support] at hcount
  change K.order + (p.length + 1) = L.order + (q.length + 1) at hcount
  omega

/-- Every actual recorded route is chordless. A graph edge joining
nonconsecutive recorded positions would give a shorter actual route. -/
theorem IsMinimum.route_chordless (hL : L.IsMinimum) (i : Fin k) (p : GraphPath G)
    (hp : L.route i = some p) (a b : ℕ) (ha : a ≤ p.length) (hb : b ≤ p.length)
    (hgap : a + 2 ≤ b) : ¬ G.Adj (p.walk.getVert a) (p.walk.getVert b) := by
  intro hadj
  let w : G.Walk p.start p.finish := (p.walk.take a).append (.cons hadj (p.walk.drop b))
  have hwlen : w.length < p.length := by
    have hw : w.length = a + 1 + (p.length - b) := by
      simp only [w, SimpleGraph.Walk.length_append, SimpleGraph.Walk.length_cons,
        SimpleGraph.Walk.take_length, SimpleGraph.Walk.drop_length]
      change min a p.length + (p.length - b + 1) = a + 1 + (p.length - b)
      rw [Nat.min_eq_left ha]
      omega
    omega
  let q := GraphPath.ofWalk w
  have hsub : q.walk.support.toFinset ⊆ L.branch i := by
    intro x hx
    have hxw : x ∈ w.support := GraphPath.ofWalk_vertices_subset w (List.mem_toFinset.mp hx)
    simp only [w, SimpleGraph.Walk.mem_support_append_iff, SimpleGraph.Walk.support_cons, List.mem_cons] at hxw
    have hxp : x ∈ p.vertices := by
      rcases hxw with hx | hx | hx
      · exact (p.walk.isSubwalk_take a).support_subset hx
      · exact hx ▸ p.walk.getVert_mem_support a
      · exact (p.walk.isSubwalk_drop b).support_subset hx
    rw [branch_some i p hp]
    exact List.mem_toFinset.mpr hxp
  have havoid : ∀ j, j ≠ i → Disjoint q.walk.support.toFinset (L.branch j) :=
    fun j hji => (L.disjoint (fun he => hji he.symm)).mono_left hsub
  have hqle : q.length ≤ w.length := GraphPath.ofWalk_length_le w
  have hmin := hL.no_shorter_route i p hp q (L.start i p hp) (L.finish i p hp)
    ((hqle.trans hwlen.le).trans (L.length i p hp)) havoid
  omega

end HadwigerConstant.Linkage.ThomasWollan.Partial
