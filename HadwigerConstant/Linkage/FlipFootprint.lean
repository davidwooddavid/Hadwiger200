import HadwigerConstant.Linkage.Flip
import HadwigerConstant.Linkage.ReplacementFootprint

/-! # Exact removed/inserted vertices of the actual TW flip -/

set_option autoImplicit false
namespace HadwigerConstant.Linkage.ThomasWollan.Partial
open Graph Paths
open scoped Classical
universe u
variable {V : Type u} [DecidableEq V] {G : SimpleGraph V} {k bound : ℕ}
variable {ends : Fin k → Bool → V} {L : Partial G ends bound}

lemma flippedPath_footprint (hL : L.IsMinimum) (j : Fin k) (p : GraphPath G)
    (hp : L.route j = some p) (v : V) (hv : v ∉ L.vertices) (a : ℕ) (ha : a + 2 ≤ p.length)
    (hleft hright) : (flippedPath hL j p hp v hv a ha hleft hright).walk.support.toFinset =
      insert v ((L.branch j).erase (p.walk.getVert (a + 1))) := by
  let q := flippedPath hL j p hp v hv a ha hleft hright
  let u := p.walk.getVert (a + 1)
  have hu : u ∈ L.branch j := by
    rw [branch_some j p hp]
    exact List.mem_toFinset.mpr (p.walk.getVert_mem_support (a + 1))
  have hvbranch : v ∉ L.branch j := fun h => hv (Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _, h⟩)
  have hvp : v ∉ p.vertices := by
    intro h
    apply hvbranch
    rw [branch_some j p hp]
    exact List.mem_toFinset.mpr h
  have hnotu : u ∉ q.walk.support.toFinset := by
    intro h
    exact flipWalk_omits_middle p v hvp a ha hleft hright (List.mem_toFinset.mp h)
  have hsub : q.walk.support.toFinset ⊆ insert v ((L.branch j).erase u) := by
    intro x hx
    have hx' := flippedPath_subset hL j p hp v hv a ha hleft hright hx
    rcases Finset.mem_insert.mp hx' with hxv | hxold
    · exact Finset.mem_insert.mpr (Or.inl hxv)
    · exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨fun h => hnotu (h ▸ hx), hxold⟩)
  have htarget : (insert v ((L.branch j).erase u)).card = (L.branch j).card := by
    rw [Finset.card_insert_of_notMem (fun h => hvbranch (Finset.mem_of_mem_erase h))]
    exact Finset.card_erase_add_one hu
  have hqcard : q.walk.support.toFinset.card = (L.branch j).card := by
    rw [branch_some j p hp, List.toFinset_card_of_nodup q.simple.support_nodup,
      List.toFinset_card_of_nodup p.simple.support_nodup, SimpleGraph.Walk.length_support,
      SimpleGraph.Walk.length_support]
    exact congrArg (fun n : ℕ => n + 1) (flippedPath_length hL j p hp v hv a ha hleft hright)
  exact Finset.eq_of_subset_of_card_le hsub (by rw [htarget, hqcard])

lemma flip_vertices (hL : L.IsMinimum) (j : Fin k) (p : GraphPath G)
    (hp : L.route j = some p) (v : V) (hv : v ∉ L.vertices) (a : ℕ) (ha : a + 2 ≤ p.length)
    (hleft hright) : (flip hL j p hp v hv a ha hleft hright).vertices =
      insert v (L.vertices.erase (p.walk.getVert (a + 1))) := by
  apply L.replace_vertices_erase j v hv (flippedPath hL j p hp v hv a ha hleft hright)
    (L.start j p hp) (L.finish j p hp)
    ((flippedPath_length hL j p hp v hv a ha hleft hright).le.trans (L.length j p hp))
    (flippedPath_subset hL j p hp v hv a ha hleft hright) (p.walk.getVert (a + 1))
  · rw [branch_some j p hp]
    exact List.mem_toFinset.mpr (p.walk.getVert_mem_support (a + 1))
  · exact flippedPath_footprint hL j p hp v hv a ha hleft hright

lemma flip_route_other (hL : L.IsMinimum) (j : Fin k) (p : GraphPath G)
    (hp : L.route j = some p) (v : V) (hv : v ∉ L.vertices) (a : ℕ) (ha : a + 2 ≤ p.length)
    (hleft hright) (i : Fin k) (hij : i ≠ j) :
    (flip hL j p hp v hv a ha hleft hright).route i = L.route i := by
  simp only [flip, replace, Function.update_of_ne hij]

lemma flip_unresolved (hL : L.IsMinimum) (j : Fin k) (p : GraphPath G)
    (hp : L.route j = some p) (v : V) (hv : v ∉ L.vertices) (a : ℕ) (ha : a + 2 ≤ p.length)
    (hleft hright) (i : Fin k) (hi : L.route i = none) :
    (flip hL j p hp v hv a ha hleft hright).route i = none := by
  have hij : i ≠ j := by intro h; subst i; rw [hi] at hp; cases hp
  rw [flip_route_other hL j p hp v hv a ha hleft hright i hij]
  exact hi

end HadwigerConstant.Linkage.ThomasWollan.Partial
