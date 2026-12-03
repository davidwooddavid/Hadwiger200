import HadwigerConstant.Linkage.Partial

/-! # Exact one-path replacements in bounded partial linkages -/

set_option autoImplicit false
namespace HadwigerConstant.Linkage.ThomasWollan.Partial
open Graph Paths
open scoped Classical
universe u
variable {V : Type u} [DecidableEq V] {G : SimpleGraph V} {k bound : ℕ}
variable {ends : Fin k → Bool → V}

/-- Replace one resolved path, using only its old vertices and one vertex
outside the entire partial linkage. -/
noncomputable def replace (L : Partial G ends bound) (i : Fin k) (v : V) (hv : v ∉ L.vertices)
    (q : GraphPath G) (hs : q.start = ends i false) (ht : q.finish = ends i true)
    (hlen : q.length ≤ bound) (hsub : q.walk.support.toFinset ⊆ insert v (L.branch i)) :
    Partial G ends bound where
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
    have hd (j : Fin k) (hji : j ≠ i) : Disjoint q.walk.support.toFinset (L.branch j) := by
      apply Finset.disjoint_left.mpr
      intro x hx hjx
      rcases Finset.mem_insert.mp (hsub hx) with rfl | hxi
      · exact hv (Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _, hjx⟩)
      · exact Finset.disjoint_left.mp (L.disjoint hji.symm) hxi hjx
    intro j l hjl
    by_cases hj : j = i
    · subst j
      simpa only [Function.update_self, Function.update_of_ne hjl.symm, branch, routeSupport] using hd l hjl.symm
    · by_cases hl : l = i
      · subst l
        simpa only [Function.update_self, Function.update_of_ne hj, branch, routeSupport] using (hd j hj).symm
      · simpa only [Function.update_of_ne hj, Function.update_of_ne hl] using L.disjoint hjl

lemma replace_branch_self (L : Partial G ends bound) (i : Fin k) (v : V) (hv : v ∉ L.vertices)
    (q : GraphPath G) (hs : q.start = ends i false) (ht : q.finish = ends i true)
    (hlen : q.length ≤ bound) (hsub : q.walk.support.toFinset ⊆ insert v (L.branch i)) :
    (L.replace i v hv q hs ht hlen hsub).branch i = q.walk.support.toFinset := by
  simp [branch, replace, routeSupport]

lemma replace_branch_other (L : Partial G ends bound) (i j : Fin k) (hji : j ≠ i)
    (v : V) (hv : v ∉ L.vertices) (q : GraphPath G) (hs : q.start = ends i false) (ht : q.finish = ends i true)
    (hlen : q.length ≤ bound) (hsub : q.walk.support.toFinset ⊆ insert v (L.branch i)) :
    (L.replace i v hv q hs ht hlen hsub).branch j = L.branch j := by
  simp only [branch, replace, Function.update_of_ne hji]

lemma replace_resolvedCount (L : Partial G ends bound) (i : Fin k) {p : GraphPath G}
    (hp : L.route i = some p) (v : V) (hv : v ∉ L.vertices) (q : GraphPath G) (hs : q.start = ends i false) (ht : q.finish = ends i true)
    (hlen : q.length ≤ bound) (hsub : q.walk.support.toFinset ⊆ insert v (L.branch i)) :
    (L.replace i v hv q hs ht hlen hsub).resolvedCount = L.resolvedCount := by
  have heq : (L.replace i v hv q hs ht hlen hsub).resolved = L.resolved := by
    ext j
    by_cases hj : j = i
    · subst j; simp [resolved, replace, hp]
    · simp [resolved, replace, hj]
  exact congrArg Finset.card heq

/-- A genuinely shorter replacement decreases the exact support order. -/
lemma replace_order_lt (L : Partial G ends bound) (i : Fin k) {p : GraphPath G}
    (hp : L.route i = some p) (v : V) (hv : v ∉ L.vertices) (q : GraphPath G) (hs : q.start = ends i false) (ht : q.finish = ends i true)
    (hlen : q.length ≤ bound) (hsub : q.walk.support.toFinset ⊆ insert v (L.branch i))
    (hshort : q.length < p.length) : (L.replace i v hv q hs ht hlen hsub).order < L.order := by
  rw [order_eq_sum, order_eq_sum]
  apply Finset.sum_lt_sum
  · intro j _
    by_cases hj : j = i
    · subst j
      rw [replace_branch_self]
      change q.walk.support.toFinset.card ≤ (routeSupport ends i (L.route i)).card
      rw [hp]
      simp only [routeSupport, List.toFinset_card_of_nodup q.simple.support_nodup,
        List.toFinset_card_of_nodup p.simple.support_nodup, SimpleGraph.Walk.length_support]
      change q.length + 1 ≤ p.length + 1
      omega
    · rw [replace_branch_other L i j hj]
  · refine ⟨i, Finset.mem_univ _, ?_⟩
    rw [replace_branch_self]
    change q.walk.support.toFinset.card < (routeSupport ends i (L.route i)).card
    rw [hp]
    simp only [routeSupport, List.toFinset_card_of_nodup q.simple.support_nodup,
      List.toFinset_card_of_nodup p.simple.support_nodup, SimpleGraph.Walk.length_support]
    change q.length + 1 < p.length + 1
    omega

/-- A minimum partial linkage forbids every actual shorter exterior replacement. -/
lemma IsMinimum.no_shorter_replacement {L : Partial G ends bound} (hL : L.IsMinimum)
    (i : Fin k) {p : GraphPath G} (hp : L.route i = some p)
    (v : V) (hv : v ∉ L.vertices) (q : GraphPath G) (hs : q.start = ends i false) (ht : q.finish = ends i true)
    (hlen : q.length ≤ bound) (hsub : q.walk.support.toFinset ⊆ insert v (L.branch i)) : ¬ q.length < p.length := by
  intro hshort
  let K := L.replace i v hv q hs ht hlen hsub
  have hsame : K.resolvedCount = L.resolvedCount := L.replace_resolvedCount i hp v hv q hs ht hlen hsub
  exact (not_lt_of_ge (hL.2 K hsame)) (L.replace_order_lt i hp v hv q hs ht hlen hsub hshort)

end HadwigerConstant.Linkage.ThomasWollan.Partial
