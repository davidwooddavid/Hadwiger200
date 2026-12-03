import HadwigerConstant.Linkage.OneSidedMinimum
import HadwigerConstant.Linkage.OneSidedConnectors
import HadwigerConstant.Linkage.ShortRouteShapes

/-! # The second literal exchange in the heavy-path case of TW Claim4.10 -/

set_option autoImplicit false
namespace HadwigerConstant.Linkage.ThomasWollan.Partial
open Graph Paths
open scoped Classical
universe u
variable {V : Type u} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {k bound : ℕ}
variable {ends : Fin k → Bool → V} {L K : Partial G ends bound}

/-- A first source exchange that leaves a central s_i-neighbour free
forces a second actual exchange with both j-sides nonempty. -/
theorem NoBothSides.no_central_exchange (hNoBoth : NoBothSides G ends bound)
    (hL : L.IsMinimum) (hK : K.IsMinimum) (hupper : bound ≤ 5) (hbound : 5 ≤ bound)
    (hinj : Function.Injective (Function.uncurry ends))
    (horder : Fintype.card V ≤ 10 * k) (hdegree : ∀ v, 5 * k ≤ G.degree v)
    (i j : Fin k) (hij : i ≠ j) (hi : L.route i = none) (hS : L.side i false = ∅)
    (p : GraphPath G) (hp : L.route j = some p) (hplen : 4 ≤ p.length)
    (hKj : K.route j = none)
    (hother : ∀ l, l ≠ i → l ≠ j → K.route l = L.route l)
    (u : V) (huB : u ∈ L.branch j) (huK : u ∈ K.vertices)
    (hus : u ≠ ends j false) (hut : u ≠ ends j true)
    (r : V) (hrB : r ∈ L.branch j) (hrK : r ∉ K.vertices)
    (hrs : r ≠ ends j false) (hrt : r ≠ ends j true)
    (hsi : G.Adj (ends i false) r)
    (hrNS : ¬ G.Adj (ends j false) r) (hrNT : ¬ G.Adj (ends j true) r) : False := by
  have hends : ends j false ≠ ends j true := by
    intro he
    have hb : false = true := congrArg Prod.snd (@hinj (j, false) (j, true) he)
    cases hb
  have hthree : ({ends j false, ends j true, u} : Finset V).card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; exact ⟨hends, fun h => hus h.symm⟩),
      Finset.card_insert_of_notMem (by simpa only [Finset.mem_singleton] using (fun h => hut h.symm)), Finset.card_singleton]
  have hthreeSub : ({ends j false, ends j true, u} : Finset V) ⊆ L.branch j ∩ K.vertices := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl
    · exact Finset.mem_inter.mpr ⟨L.endpoint_mem_branch j false, K.endpoint_mem j false⟩
    · exact Finset.mem_inter.mpr ⟨L.endpoint_mem_branch j true, K.endpoint_mem j true⟩
    · exact Finset.mem_inter.mpr ⟨huB, huK⟩
  have hthreeCount := Finset.card_le_card hthreeSub
  rw [hthree] at hthreeCount
  have hPcard : (L.branch j).card ≤ 6 := by
    rw [branch_some j p hp, List.toFinset_card_of_nodup p.simple.support_nodup,
      SimpleGraph.Walk.length_support]
    change p.length + 1 ≤ 6
    have := L.length j p hp
    omega
  have hsplitP := Finset.card_sdiff_add_card_inter (L.branch j) K.vertices
  have hfree : (L.branch j \ K.vertices).card ≤ 3 := by omega
  have hfive := hK.first_neighborhood_five (by omega) hinj horder hdegree j hKj r hrK
  have hlt : (L.branch j \ K.vertices).card <
      (G.neighborFinset r ∩ (K.firstNeighbors j false ∪ K.firstNeighbors j true)).card := by omega
  obtain ⟨v, hvN, hvNot⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  obtain ⟨hvr, hvF⟩ := Finset.mem_inter.mp hvN
  have hvK : v ∉ K.vertices := by
    rcases Finset.mem_union.mp hvF with hvF | hvF
    · exact (Finset.mem_sdiff.mp hvF).2
    · exact (Finset.mem_sdiff.mp hvF).2
  have hvB : v ∉ L.branch j := fun hv => hvNot (Finset.mem_sdiff.mpr ⟨hv, hvK⟩)
  have hvL : v ∉ L.vertices := swap_vertex_outside_old hi hother v hvK hvB
  have hvUnion : v ∈ L.side i false ∪ L.side i true := by
    rw [hL.sides_cover hbound hinj horder hdegree i hi]
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hvL⟩
  have hvT : v ∈ L.side i true := by
    rw [hS, Finset.empty_union] at hvUnion
    exact hvUnion
  obtain ⟨w, hwlen, hwclean, hwfoot⟩ := one_internal_connector L i j v hvT r hrB hrs hrt hsi
    ((G.mem_neighborFinset _ _).mp hvr)
  obtain ⟨hwPath, J, hJ, hJorder, hJi, hJj, hJother⟩ := hL.swap_walk hinj i j hij hi p hp w (hwlen.trans hplen) hwclean
  let q' : GraphPath G := ⟨ends i false, ends i true, w, hwPath⟩
  have no_old_end (b : Bool) : ends i b ∉ L.branch j := fun hx =>
    Finset.disjoint_left.mp (L.disjoint hij) (L.endpoint_mem_branch i b) hx
  have avoid_w (x : V) (hxB : x ∈ L.branch j) (b : Bool)
      (hxAdj : G.Adj (ends j b) x) (hrNot : ¬ G.Adj (ends j b) r) : x ∉ q'.vertices := by
    intro hxw
    have hxL : x ∈ L.vertices := Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _, hxB⟩
    rcases hwfoot x hxw hxL with hx | hx | hx
    · exact no_old_end false (hx ▸ hxB)
    · exact no_old_end true (hx ▸ hxB)
    · exact hrNot (hx ▸ hxAdj)
  have hadjS : G.Adj (ends j false) (p.walk.getVert 1) := by
    have hh := p.walk.adj_getVert_succ (i := 0) (by change 0 < p.length; omega)
    simpa only [SimpleGraph.Walk.getVert_zero, L.start j p hp] using hh
  have hadjT : G.Adj (ends j true) (p.walk.getVert (p.length - 1)) := by
    have hh := p.walk.adj_getVert_succ (i := p.length - 1) (by change p.length - 1 < p.length; omega)
    have hpidx : p.length - 1 + 1 = p.length := by omega
    rw [hpidx] at hh
    have hlast : p.walk.getVert p.length = ends j true := by
      change p.walk.getVert p.walk.length = ends j true
      rw [SimpleGraph.Walk.getVert_length, L.finish j p hp]
    rw [hlast] at hh
    exact hh.symm
  have hsFirst : p.walk.getVert 1 ∈ J.firstNeighbors j false :=
    swap_first_neighbor q' hJi hJj hJother _ (position_mem_branch j p hp 1)
      (position_ne_start j p hp 1 (by omega) (by omega))
      (position_ne_finish j p hp 1 (by omega))
      (avoid_w _ (position_mem_branch j p hp 1) false hadjS hrNS) false hadjS
  have htFirst : p.walk.getVert (p.length - 1) ∈ J.firstNeighbors j true :=
    swap_first_neighbor q' hJi hJj hJother _ (position_mem_branch j p hp (p.length - 1))
      (position_ne_start j p hp (p.length - 1) (by omega) (by omega))
      (position_ne_finish j p hp (p.length - 1) (by omega))
      (avoid_w _ (position_mem_branch j p hp (p.length - 1)) true hadjT hrNT) true hadjT
  exact hNoBoth ⟨J, j, hJ, hJj, ⟨_, J.firstNeighbors_subset_side j false hsFirst⟩,
    ⟨_, J.firstNeighbors_subset_side j true htFirst⟩⟩

end HadwigerConstant.Linkage.ThomasWollan.Partial
