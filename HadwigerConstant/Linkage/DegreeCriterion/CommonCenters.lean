import HadwigerConstant.Linkage.DegreeCriterion.TwoEdgePartial
import HadwigerConstant.Linkage.RoutePositions

/-! # Literal resolved triples and their named common-neighbour centres -/
set_option autoImplicit false
namespace HadwigerConstant.Linkage.DegreeCriterion
open Graph Paths
open scoped Classical
universe u
variable {V : Type u} [DecidableEq V] {G : SimpleGraph V} {k : ℕ}
variable {ends : Fin k → Bool → V}

lemma support_length_two (p : GraphPath G) (hplen : p.length = 2) :
    p.walk.support.toFinset = {p.start, p.walk.getVert 1, p.finish} := by
  ext x
  constructor
  · intro hx
    obtain ⟨n, hnx, hn⟩ := p.walk.mem_support_iff_exists_getVert.mp (List.mem_toFinset.mp hx)
    have hn2 : n ≤ 2 := by change n ≤ p.length at hn; omega
    have hcases : n = 0 ∨ n = 1 ∨ n = 2 := by omega
    simp only [Finset.mem_insert, Finset.mem_singleton]
    rcases hcases with rfl | rfl | rfl
    · exact Or.inl (hnx.symm.trans p.walk.getVert_zero)
    · exact Or.inr (Or.inl hnx.symm)
    · right; right
      have hl : p.walk.getVert 2 = p.finish := by
        rw [← hplen]
        change p.walk.getVert p.walk.length = p.finish
        exact p.walk.getVert_length
      exact hnx.symm.trans hl
  · intro hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl
    · exact List.mem_toFinset.mpr p.walk.start_mem_support
    · exact List.mem_toFinset.mpr (p.walk.getVert_mem_support 1)
    · exact List.mem_toFinset.mpr p.walk.end_mem_support

lemma branch_eq_triple (L : ThomasWollan.Partial G ends 2) (i : Fin k) (p : GraphPath G)
    (hp : L.route i = some p) (hplen : p.length = 2) :
    L.branch i = {ends i false, p.walk.getVert 1, ends i true} := by
  rw [ThomasWollan.Partial.branch_some i p hp, support_length_two p hplen]
  exact congrArg₂ (fun s t : V => ({s, p.walk.getVert 1, t} : Finset V)) (L.start i p hp) (L.finish i p hp)

lemma center_not_terminal (L : ThomasWollan.Partial G ends 2) (i : Fin k) (p : GraphPath G)
    (hp : L.route i = some p) (hplen : p.length = 2) (j : Fin k) (b : Bool) :
    p.walk.getVert 1 ≠ ends j b := by
  by_cases hij : i = j
  · subst j
    cases b
    · exact ThomasWollan.Partial.position_ne_start i p hp 1 (by omega) (by omega)
    · exact ThomasWollan.Partial.position_ne_finish i p hp 1 (by omega)
  · intro he
    have hc := ThomasWollan.Partial.position_mem_branch i p hp 1
    have hj := L.endpoint_mem_branch j b
    exact Finset.disjoint_left.mp (L.disjoint hij) hc (he.symm ▸ hj)

variable [Fintype V]

lemma center_commonCandidate (L : ThomasWollan.Partial G ends 2) (i : Fin k) (p : GraphPath G)
    (hp : L.route i = some p) (hplen : p.length = 2) :
    p.walk.getVert 1 ∈ commonCandidates G ends i := by
  apply (mem_commonCandidates G ends i _).mpr
  have hs : G.Adj (ends i false) (p.walk.getVert 1) := by
    have hh := p.walk.adj_getVert_succ (i := 0) (by change 0 < p.length; omega)
    simpa only [p.walk.getVert_zero, L.start i p hp] using hh
  have ht : G.Adj (ends i true) (p.walk.getVert 1) := by
    have hh := p.walk.adj_getVert_succ (i := 1) (by change 1 < p.length; omega)
    have hl : p.walk.getVert 2 = ends i true := by
      rw [← hplen]
      change p.walk.getVert p.walk.length = ends i true
      rw [SimpleGraph.Walk.getVert_length, L.finish i p hp]
    rw [show 1 + 1 = 2 by rfl, hl] at hh
    exact hh.symm
  refine ⟨⟨hs, ht⟩, ?_⟩
  intro hroot
  obtain ⟨j, h | h⟩ := (Graph.mem_pairEnds_iff ends _).mp hroot
  · exact center_not_terminal L i p hp hplen j false h
  · exact center_not_terminal L i p hp hplen j true h

omit [Fintype V] in
/-- Every old-linkage vertex outside all terminals is exactly the actual
middle of one resolved triple, which is the dichotomy in Lemma3.2. -/
lemma vertex_outside_terminals_is_center (hinj : Function.Injective (Function.uncurry ends))
    (hNonAdj : ∀ i, ¬ G.Adj (ends i false) (ends i true))
    (L : ThomasWollan.Partial G ends 2) (x : V) (hx : x ∈ L.vertices) (hxRoot : x ∉ Graph.pairEnds ends) :
    ∃ (i : Fin k) (p : GraphPath G), L.route i = some p ∧ p.length = 2 ∧ x = p.walk.getVert 1 := by
  obtain ⟨i, _, hxi⟩ := Finset.mem_biUnion.mp hx
  cases hp : L.route i with
  | none =>
    simp only [ThomasWollan.Partial.branch, hp, ThomasWollan.routeSupport, Finset.mem_insert, Finset.mem_singleton] at hxi
    rcases hxi with he | he
    · exact (hxRoot (he.symm ▸ Graph.left_mem_pairEnds ends i)).elim
    · exact (hxRoot (he.symm ▸ Graph.right_mem_pairEnds ends i)).elim
  | some p =>
    have hplen := two_edge_route_length hinj hNonAdj L i p hp
    rw [branch_eq_triple L i p hp hplen] at hxi
    simp only [Finset.mem_insert, Finset.mem_singleton] at hxi
    rcases hxi with he | he | he
    · exact (hxRoot (he.symm ▸ Graph.left_mem_pairEnds ends i)).elim
    · exact ⟨i, p, hp, hplen, he⟩
    · exact (hxRoot (he.symm ▸ Graph.right_mem_pairEnds ends i)).elim

end HadwigerConstant.Linkage.DegreeCriterion
