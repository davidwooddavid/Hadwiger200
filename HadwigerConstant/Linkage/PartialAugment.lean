import HadwigerConstant.Linkage.PartialReplace

/-! # Resolving an unresolved pair through an actual exterior connector -/

set_option autoImplicit false
namespace HadwigerConstant.Linkage.ThomasWollan.Partial
open Graph Paths
open scoped Classical
universe u
variable {V : Type u} [DecidableEq V] {G : SimpleGraph V} {k bound : ℕ}
variable {ends : Fin k → Bool → V} {L : Partial G ends bound}

lemma replace_resolvedCount_succ (L : Partial G ends bound) (i : Fin k) (hi : L.route i = none)
    (v : V) (hv : v ∉ L.vertices) (q : GraphPath G)
    (hs : q.start = ends i false) (ht : q.finish = ends i true) (hlen : q.length ≤ bound)
    (hsub : q.walk.support.toFinset ⊆ insert v (L.branch i)) :
    (L.replace i v hv q hs ht hlen hsub).resolvedCount = L.resolvedCount + 1 := by
  have heq : (L.replace i v hv q hs ht hlen hsub).resolved = insert i L.resolved := by
    ext j
    by_cases hj : j = i
    · subst j; simp [resolved, replace]
    · simp [resolved, replace, hj]
  have hnot : i ∉ L.resolved := by simp [resolved, hi]
  change (L.replace i v hv q hs ht hlen hsub).resolved.card = L.resolved.card + 1
  rw [heq, Finset.card_insert_of_notMem hnot]

lemma IsMinimum.no_new_connector (hL : L.IsMinimum) (i : Fin k) (hi : L.route i = none)
    (v : V) (hv : v ∉ L.vertices) (q : GraphPath G)
    (hs : q.start = ends i false) (ht : q.finish = ends i true) (hlen : q.length ≤ bound)
    (hsub : q.walk.support.toFinset ⊆ insert v (L.branch i)) : False := by
  have hmax := hL.1 (L.replace i v hv q hs ht hlen hsub)
  rw [L.replace_resolvedCount_succ i hi v hv q hs ht hlen hsub] at hmax
  omega

/-- An unresolved pair has no common exterior neighbour, since that
would resolve the pair by a path of length two. -/
lemma IsMinimum.no_common_unresolved (hL : L.IsMinimum) (hbound : 2 ≤ bound)
    (i : Fin k) (hi : L.route i = none) (v : V) (hv : v ∉ L.vertices) :
    ¬ (G.Adj v (ends i false) ∧ G.Adj v (ends i true)) := by
  rintro ⟨hvs, hvt⟩
  obtain ⟨q, hs, ht, hl, hwithin⟩ := two_edge_path hvs.symm hvt
  apply hL.no_new_connector i hi v hv q hs ht (hl.trans hbound)
  intro x hx
  have hmem := hwithin x (List.mem_toFinset.mp hx)
  rcases hmem with h | h | h
  · exact Finset.mem_insert_of_mem (by simp only [branch, hi, routeSupport, Finset.mem_insert]; exact Or.inl h)
  · exact Finset.mem_insert_of_mem (by simp only [branch, hi, routeSupport, Finset.mem_insert, Finset.mem_singleton]; exact Or.inr h)
  · exact Finset.mem_insert.mpr (Or.inl h)

/-- The unresolved pair contributes at most one neighbour to every
exterior vertex, giving the exact saving two in3k-2. -/
lemma IsMinimum.unresolved_neighbors_le_one [Fintype V]
    (hL : L.IsMinimum) (hbound : 2 ≤ bound)
    (i : Fin k) (hi : L.route i = none) (v : V) (hv : v ∉ L.vertices) :
    (G.neighborFinset v ∩ L.branch i).card ≤ 1 := by
  apply Finset.card_le_one.mpr
  intro x hx y hy
  obtain ⟨hxN, hxB⟩ := Finset.mem_inter.mp hx
  obtain ⟨hyN, hyB⟩ := Finset.mem_inter.mp hy
  have hxadj := (G.mem_neighborFinset v x).mp hxN
  have hyadj := (G.mem_neighborFinset v y).mp hyN
  have hxpair : x = ends i false ∨ x = ends i true := by
    simpa only [branch, hi, routeSupport, Finset.mem_insert, Finset.mem_singleton] using hxB
  have hypair : y = ends i false ∨ y = ends i true := by
    simpa only [branch, hi, routeSupport, Finset.mem_insert, Finset.mem_singleton] using hyB
  rcases hxpair with rfl | rfl <;> rcases hypair with rfl | rfl
  · rfl
  · exact (hL.no_common_unresolved hbound i hi v hv ⟨hxadj, hyadj⟩).elim
  · exact (hL.no_common_unresolved hbound i hi v hv ⟨hyadj, hxadj⟩).elim
  · rfl

end HadwigerConstant.Linkage.ThomasWollan.Partial
