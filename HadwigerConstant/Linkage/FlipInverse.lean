import HadwigerConstant.Linkage.FlipIndices
import HadwigerConstant.Linkage.FlipFootprint

/-! # The actual reverse of a literal TW vertex flip -/

set_option autoImplicit false
namespace HadwigerConstant.Linkage.ThomasWollan.Partial
open Graph Paths
open scoped Classical
universe u
variable {V : Type u} [DecidableEq V] {G : SimpleGraph V} {k bound : ℕ}
variable {ends : Fin k → Bool → V} {L : Partial G ends bound}

omit [DecidableEq V] in
lemma path_eq_of_walk {p q : GraphPath G} (hs : p.start = q.start) (ht : p.finish = q.finish)
    (hw : HEq p.walk q.walk) : p = q := by
  cases p
  cases q
  simp only [GraphPath.mk.injEq]
  exact ⟨hs, ht, hw⟩

/-- The three consecutive old neighbours give an actual reverse flip
on the same path indices, whose result is literally the original linkage. -/
theorem inverse_flip_exists (hL : L.IsMinimum) (j : Fin k) (p : GraphPath G)
    (hp : L.route j = some p) (v : V) (hv : v ∉ L.vertices) (a : ℕ) (ha : a + 2 ≤ p.length)
    (hleft : G.Adj v (p.walk.getVert a)) (hmid : G.Adj v (p.walk.getVert (a + 1)))
    (hright : G.Adj v (p.walk.getVert (a + 2))) :
    let K := flip hL j p hp v hv a ha hleft hright
    let q := flippedPath hL j p hp v hv a ha hleft hright
    let u := p.walk.getVert (a + 1)
    ∃ (hu : u ∉ K.vertices) (hq : K.route j = some q) (haq : a + 2 ≤ q.length)
      (hl : G.Adj u (q.walk.getVert a)) (_hm : G.Adj u (q.walk.getVert (a + 1)))
      (hr : G.Adj u (q.walk.getVert (a + 2))),
      flip (flip_minimum hL j p hp v hv a ha hleft hright) j q hq u hu a haq hl hr = L := by
  let K := flip hL j p hp v hv a ha hleft hright
  let q := flippedPath hL j p hp v hv a ha hleft hright
  let u := p.walk.getVert (a + 1)
  have huL : u ∈ L.vertices := by
    apply Finset.mem_biUnion.mpr
    refine ⟨j, Finset.mem_univ _, ?_⟩
    rw [branch_some j p hp]
    exact List.mem_toFinset.mpr (p.walk.getVert_mem_support (a + 1))
  have huv : u ≠ v := fun h => hv (h ▸ huL)
  have hu : u ∉ K.vertices := by rw [flip_vertices]; simp [huv, u]
  have hq : K.route j = some q := by simp only [K, flip, replace, Function.update_self]; rfl
  have haq : a + 2 ≤ q.length := by rw [flippedPath_length]; exact ha
  have hK : K.IsMinimum := flip_minimum hL j p hp v hv a ha hleft hright
  have haWalk : a + 2 ≤ p.walk.length := ha
  have hl : G.Adj u (q.walk.getVert a) := by
    rw [flippedPath_getVert, if_neg (by omega : a ≠ a + 1)]
    exact (p.walk.adj_getVert_succ (by omega : a < p.walk.length)).symm
  have hm : G.Adj u (q.walk.getVert (a + 1)) := by
    rw [flippedPath_getVert, if_pos rfl]
    exact hmid.symm
  have hr : G.Adj u (q.walk.getVert (a + 2)) := by
    rw [flippedPath_getVert, if_neg (by omega : a + 2 ≠ a + 1)]
    exact p.walk.adj_getVert_succ (by omega : a + 1 < p.walk.length)
  let back := flippedPath hK j q hq u hu a haq hl hr
  have hvertices (n : ℕ) : back.walk.getVert n = p.walk.getVert n := by
    rw [flippedPath_getVert]
    have hqvert : q.walk.getVert n = if n = a + 1 then v else p.walk.getVert n :=
      flippedPath_getVert hL j p hp v hv a ha hleft hright n
    rw [hqvert]
    by_cases hn : n = a + 1
    · simp only [if_pos hn]
      exact congrArg p.walk.getVert hn.symm
    · simp only [if_neg hn]
  have hbackwalk : back.walk = p.walk := SimpleGraph.Walk.ext_getVert hvertices
  have hback : back = p := path_eq_of_walk rfl rfl (heq_of_eq hbackwalk)
  refine ⟨hu, hq, haq, hl, hm, hr, ?_⟩
  apply ext_routes
  intro i
  by_cases hij : i = j
  · subst i
    change Function.update K.route j (some back) j = L.route j
    rw [Function.update_self, hback]
    exact hp.symm
  · change Function.update K.route j (some back) i = L.route i
    rw [Function.update_of_ne hij]
    exact flip_route_other hL j p hp v hv a ha hleft hright i hij

end HadwigerConstant.Linkage.ThomasWollan.Partial
