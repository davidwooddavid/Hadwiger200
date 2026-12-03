import HadwigerConstant.Linkage.SideBounds

/-! # Side robustness under one deleted residual vertex in TW Claim4.6 -/

set_option autoImplicit false
namespace HadwigerConstant.Linkage.ThomasWollan.Partial
open Graph Paths
open scoped Classical
universe u
variable {V : Type u} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {k bound : ℕ}
variable {ends : Fin k → Bool → V} {L : Partial G ends bound}

lemma IsMinimum.own_first_neighbors_many (hL : L.IsMinimum) (hbound : 5 ≤ bound)
    (hinj : Function.Injective (Function.uncurry ends))
    (horder : Fintype.card V ≤ 10 * k) (hdegree : ∀ v, 5 * k ≤ G.degree v)
    (i : Fin k) (hi : L.route i = none) (b : Bool) (v : V) (hv : v ∈ L.side i b) :
    5 ≤ (G.neighborFinset v ∩ L.firstNeighbors i b).card := by
  have hmany := hL.first_neighborhood_five (by omega) hinj horder hdegree i hi v (L.side_outside i b hv)
  have hanti := (hL.sides_disjoint_anticomplete hbound i hi).2
  have hsub : G.neighborFinset v ∩ (L.firstNeighbors i false ∪ L.firstNeighbors i true) ⊆
      G.neighborFinset v ∩ L.firstNeighbors i b := by
    intro w hw
    obtain ⟨hwN, hwF⟩ := Finset.mem_inter.mp hw
    have hvw := (G.mem_neighborFinset v w).mp hwN
    refine Finset.mem_inter.mpr ⟨hwN, ?_⟩
    cases b
    · rcases Finset.mem_union.mp hwF with hwS | hwT
      · exact hwS
      · exact (hanti v hv w (L.firstNeighbors_subset_side i true hwT) hvw).elim
    · rcases Finset.mem_union.mp hwF with hwS | hwT
      · exact (hanti w (L.firstNeighbors_subset_side i false hwS) v hv hvw.symm).elim
      · exact hwT
  exact hmany.trans (Finset.card_le_card hsub)

/-- A side vertex retains a first-neighbour witness after any one named
residual vertex is removed. -/
lemma IsMinimum.own_first_neighbor_avoiding (hL : L.IsMinimum) (hbound : 5 ≤ bound)
    (hinj : Function.Injective (Function.uncurry ends))
    (horder : Fintype.card V ≤ 10 * k) (hdegree : ∀ v, 5 * k ≤ G.degree v)
    (i : Fin k) (hi : L.route i = none) (b : Bool) (x : V) (hx : x ∈ L.side i b) (v : V) :
    ∃ y ∈ L.firstNeighbors i b, G.Adj x y ∧ y ≠ v := by
  have hm := hL.own_first_neighbors_many hbound hinj horder hdegree i hi b x hx
  have hcard : ({v} : Finset V).card < (G.neighborFinset x ∩ L.firstNeighbors i b).card := by simp; omega
  obtain ⟨y, hy, hynot⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard
  obtain ⟨hyN, hyF⟩ := Finset.mem_inter.mp hy
  exact ⟨y, hyF, (G.mem_neighborFinset x y).mp hyN, by simpa only [Finset.mem_singleton] using hynot⟩

end HadwigerConstant.Linkage.ThomasWollan.Partial
