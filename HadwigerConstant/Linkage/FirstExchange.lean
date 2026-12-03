import HadwigerConstant.Linkage.CentralExchange
import HadwigerConstant.Linkage.SwapConsequences

/-! # The two possible footprints of the first heavy-path exchange -/
set_option autoImplicit false
namespace HadwigerConstant.Linkage.ThomasWollan.Partial
open Graph Paths
open scoped Classical
universe u
variable {V : Type u} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {k bound : ℕ}
variable {ends : Fin k → Bool → V} {L : Partial G ends bound}

def SwapFootprint (L : Partial G ends bound) (i : Fin k) (U : Finset V)
    (w : G.Walk (ends i false) (ends i true)) : Prop :=
  ∀ x ∈ w.support, x ∈ L.vertices → x = ends i false ∨ x = ends i true ∨ x ∈ U

omit [Fintype V] in
lemma SwapFootprint.avoids_old {i j : Fin k} {U : Finset V}
    {w : G.Walk (ends i false) (ends i true)} (hfoot : L.SwapFootprint i U w) (hij : i ≠ j)
    (x : V) (hxB : x ∈ L.branch j) (hxU : x ∉ U) : x ∉ w.support := by
  intro hxw
  have hxL : x ∈ L.vertices := Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _, hxB⟩
  rcases hfoot x hxw hxL with hx | hx | hx
  · exact Finset.disjoint_left.mp (L.disjoint hij) (hx ▸ L.endpoint_mem_branch i false) hxB
  · exact Finset.disjoint_left.mp (L.disjoint hij) (hx ▸ L.endpoint_mem_branch i true) hxB
  · exact hxU hx

/-- If the first clean connector omits both old near-end vertices, the
actual new j-sides are already both nonempty. -/
theorem NoBothSides.no_exchange_avoiding_near_ends (hNoBoth : NoBothSides G ends bound)
    (hL : L.IsMinimum) (hinj : Function.Injective (Function.uncurry ends))
    (i j : Fin k) (hij : i ≠ j) (hi : L.route i = none)
    (p : GraphPath G) (hp : L.route j = some p) (hplen : 3 ≤ p.length)
    (w : G.Walk (ends i false) (ends i true)) (hwlen : w.length ≤ p.length)
    (hwclean : L.SwapClean i j w) (U : Finset V) (hwfoot : L.SwapFootprint i U w)
    (hS : p.walk.getVert 1 ∉ U) (hT : p.walk.getVert (p.length - 1) ∉ U) : False := by
  obtain ⟨hwPath, K, hK, horder, hKi, hKj, hother⟩ := hL.swap_walk hinj i j hij hi p hp w hwlen hwclean
  let q : GraphPath G := ⟨ends i false, ends i true, w, hwPath⟩
  have hadjS : G.Adj (ends j false) (p.walk.getVert 1) := by
    have hh := p.walk.adj_getVert_succ (i := 0) (by change 0 < p.length; omega)
    simpa only [SimpleGraph.Walk.getVert_zero, L.start j p hp] using hh
  have hadjT : G.Adj (ends j true) (p.walk.getVert (p.length - 1)) := by
    have hh := p.walk.adj_getVert_succ (i := p.length - 1) (by change p.length - 1 < p.length; omega)
    have hidx : p.length - 1 + 1 = p.length := by omega
    rw [hidx] at hh
    have hlast : p.walk.getVert p.length = ends j true := by
      change p.walk.getVert p.walk.length = ends j true
      rw [SimpleGraph.Walk.getVert_length, L.finish j p hp]
    rw [hlast] at hh
    exact hh.symm
  have hsFirst := swap_first_neighbor q hKi hKj hother _ (position_mem_branch j p hp 1)
    (position_ne_start j p hp 1 (by omega) (by omega)) (position_ne_finish j p hp 1 (by omega))
    (hwfoot.avoids_old hij _ (position_mem_branch j p hp 1) hS) false hadjS
  have htFirst := swap_first_neighbor q hKi hKj hother _ (position_mem_branch j p hp (p.length - 1))
    (position_ne_start j p hp (p.length - 1) (by omega) (by omega))
    (position_ne_finish j p hp (p.length - 1) (by omega))
    (hwfoot.avoids_old hij _ (position_mem_branch j p hp (p.length - 1)) hT) true hadjT
  exact hNoBoth ⟨K, j, hK, hKj, ⟨_, K.firstNeighbors_subset_side j false hsFirst⟩,
    ⟨_, K.firstNeighbors_subset_side j true htFirst⟩⟩

/-- A clean first connector that leaves an s_i-adjacent central vertex
free triggers the proved second source exchange. -/
theorem NoBothSides.no_exchange_missing_central (hNoBoth : NoBothSides G ends bound)
    (hL : L.IsMinimum) (hupper : bound ≤ 5) (hbound : 5 ≤ bound)
    (hinj : Function.Injective (Function.uncurry ends))
    (horder : Fintype.card V ≤ 10 * k) (hdegree : ∀ v, 5 * k ≤ G.degree v)
    (i j : Fin k) (hij : i ≠ j) (hi : L.route i = none) (hS : L.side i false = ∅)
    (p : GraphPath G) (hp : L.route j = some p) (hplen : 4 ≤ p.length)
    (w : G.Walk (ends i false) (ends i true)) (hwlen : w.length ≤ p.length)
    (hwclean : L.SwapClean i j w) (U : Finset V) (hwfoot : L.SwapFootprint i U w)
    (m : ℕ) (hm0 : 2 ≤ m) (hm : m + 2 ≤ p.length)
    (hmU : p.walk.getVert m ∉ U) (hsi : G.Adj (ends i false) (p.walk.getVert m)) : False := by
  obtain ⟨hwPath, K, hK, horderK, hKi, hKj, hother⟩ := hL.swap_walk hinj i j hij hi p hp w hwlen hwclean
  let q : GraphPath G := ⟨ends i false, ends i true, w, hwPath⟩
  obtain ⟨u, huw, huB, hus, hut⟩ := hwclean.internal_mem hL hi (hwlen.trans (L.length j p hp))
  have huK : u ∈ K.vertices := by
    apply Finset.mem_biUnion.mpr
    refine ⟨i, Finset.mem_univ _, ?_⟩
    rw [branch_some i q hKi]
    exact List.mem_toFinset.mpr huw
  have hrOut : p.walk.getVert m ∉ K.vertices := swap_frees_internal q hKi hKj hother _
    (position_mem_branch j p hp m) (position_ne_start j p hp m (by omega) (by omega))
    (position_ne_finish j p hp m (by omega)) (hwfoot.avoids_old hij _ (position_mem_branch j p hp m) hmU)
  exact hNoBoth.no_central_exchange hL hK hupper hbound hinj horder hdegree i j hij hi hS p hp hplen
    hKj hother u huB huK hus hut _ (position_mem_branch j p hp m) hrOut
    (position_ne_start j p hp m (by omega) (by omega)) (position_ne_finish j p hp m (by omega))
    hsi (hL.position_nonadjacent_start j p hp m hm0 (by omega)) (hL.position_nonadjacent_finish j p hp m hm)

end HadwigerConstant.Linkage.ThomasWollan.Partial
