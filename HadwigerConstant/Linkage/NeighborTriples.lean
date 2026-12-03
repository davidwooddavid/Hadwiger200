import HadwigerConstant.Linkage.PartialNeighbours

/-! # The three consecutive neighbour positions on an actual TW route -/

set_option autoImplicit false
namespace HadwigerConstant.Linkage.ThomasWollan.Partial
open Graph Paths
open scoped Classical
universe u
variable {V : Type u} [DecidableEq V] {G : SimpleGraph V} {k bound : ℕ}
variable {ends : Fin k → Bool → V} {L : Partial G ends bound}

/-- Three actual neighbours on a minimum route occupy all three positions
in the two-edge interval forced by Claim4.2. -/
theorem IsMinimum.three_neighbor_positions (hL : L.IsMinimum)
    (j : Fin k) (p : GraphPath G) (hp : L.route j = some p)
    (v : V) (hv : v ∉ L.vertices) (hthree : 3 ≤ (p.neighborsOn v).card) :
    ∃ a : ℕ, a + 2 ≤ p.length ∧ G.Adj v (p.walk.getVert a) ∧
      G.Adj v (p.walk.getVert (a + 1)) ∧ G.Adj v (p.walk.getVert (a + 2)) := by
  have hcard : 3 ≤ (p.neighborPositions v).card := by
    have hle : (p.neighborsOn v).card ≤ (p.neighborPositions v).card := by
      letI : DecidableEq V := Classical.decEq V
      rw [p.neighborsOn_eq_image v]
      exact Finset.card_image_le
    exact hthree.trans hle
  have hnon : (p.neighborPositions v).Nonempty := Finset.card_pos.mp (by omega)
  let a := (p.neighborPositions v).min' hnon
  have ha : a ∈ p.neighborPositions v := Finset.min'_mem _ hnon
  have haRange := (Finset.mem_filter.mp ha).1
  have haEdge := (Finset.mem_filter.mp ha).2
  have haLen : a ≤ p.length := by have := Finset.mem_range.mp haRange; omega
  have hsub : p.neighborPositions v ⊆ Finset.Icc a (a + 2) := by
    intro n hn
    have hnLen : n ≤ p.length := by
      have := Finset.mem_range.mp (Finset.mem_filter.mp hn).1
      omega
    exact Finset.mem_Icc.mpr ⟨Finset.min'_le _ n hn,
      hL.neighbor_positions_close j p hp v hv a n haLen hnLen haEdge (Finset.mem_filter.mp hn).2⟩
  have heq : p.neighborPositions v = Finset.Icc a (a + 2) :=
    Finset.eq_of_subset_of_card_le hsub (by rw [Nat.card_Icc]; omega)
  have hmid : a + 1 ∈ p.neighborPositions v := by rw [heq]; simp
  have hlast : a + 2 ∈ p.neighborPositions v := by rw [heq]; simp
  have hlastLen : a + 2 ≤ p.length := by
    have := Finset.mem_range.mp (Finset.mem_filter.mp hlast).1
    omega
  exact ⟨a, hlastLen, haEdge, (Finset.mem_filter.mp hmid).2, (Finset.mem_filter.mp hlast).2⟩

end HadwigerConstant.Linkage.ThomasWollan.Partial
