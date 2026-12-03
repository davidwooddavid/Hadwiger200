import HadwigerConstant.Linkage.RoutePositions
import HadwigerConstant.Linkage.NeighborTriples

/-! # The finite short-route configurations used in TW Claim4.10 -/

set_option autoImplicit false
namespace HadwigerConstant.Linkage.ThomasWollan.Partial
open Graph Paths
open scoped Classical
universe u
variable {V : Type u} [DecidableEq V] {G : SimpleGraph V} {k bound : ℕ}
variable {ends : Fin k → Bool → V} {L : Partial G ends bound}

lemma IsMinimum.exists_internal_neighbor (hL : L.IsMinimum)
    (j : Fin k) (p : GraphPath G) (hp : L.route j = some p)
    (v : V) (hv : v ∉ L.vertices) (hplen : 3 ≤ p.length)
    (htwo : 2 ≤ (p.neighborsOn v).card) :
    ∃ n : ℕ, 1 ≤ n ∧ n < p.length ∧ G.Adj v (p.walk.getVert n) := by
  have hcard : 2 ≤ (p.neighborPositions v).card := by
    have hle : (p.neighborsOn v).card ≤ (p.neighborPositions v).card := by
      letI : DecidableEq V := Classical.decEq V
      rw [p.neighborsOn_eq_image v]
      exact Finset.card_image_le
    exact htwo.trans hle
  by_contra h
  have hsub : p.neighborPositions v ⊆ ({0, p.length} : Finset ℕ) := by
    intro n hn
    obtain ⟨hnR, hnAdj⟩ := Finset.mem_filter.mp hn
    have hnLen : n ≤ p.length := by have := Finset.mem_range.mp hnR; omega
    have hni : ¬ (1 ≤ n ∧ n < p.length) := fun hh => h ⟨n, hh.1, hh.2, hnAdj⟩
    simp only [Finset.mem_insert, Finset.mem_singleton]
    omega
  have heq : p.neighborPositions v = ({0, p.length} : Finset ℕ) :=
    Finset.eq_of_subset_of_card_le hsub ((Finset.card_insert_le 0 {p.length}).trans (by simp; omega))
  have hfirst : 0 ∈ p.neighborPositions v := by rw [heq]; simp
  have hlast : p.length ∈ p.neighborPositions v := by rw [heq]; simp
  have hclose := hL.neighbor_positions_close j p hp v hv 0 p.length (by omega) (by rfl)
    (Finset.mem_filter.mp hfirst).2 (Finset.mem_filter.mp hlast).2
  omega

variable [Fintype V]

lemma five_neighbors_length_lower (j : Fin k) (p : GraphPath G) (hp : L.route j = some p)
    (s : V) (hfive : 5 ≤ (G.neighborFinset s ∩ L.branch j).card) : 4 ≤ p.length := by
  have hcard : (L.branch j).card = p.length + 1 := by
    rw [branch_some j p hp, List.toFinset_card_of_nodup p.simple.support_nodup,
      SimpleGraph.Walk.length_support]
    rfl
  have hle : (G.neighborFinset s ∩ L.branch j).card ≤ (L.branch j).card :=
    Finset.card_le_card Finset.inter_subset_right
  omega

/-- On a four-edge route, five neighbours mean every recorded vertex
is adjacent to s. -/
lemma five_neighbors_on_four (j : Fin k) (p : GraphPath G) (hp : L.route j = some p)
    (s : V) (hfive : 5 ≤ (G.neighborFinset s ∩ L.branch j).card) (hplen : p.length = 4)
    (n : ℕ) : G.Adj s (p.walk.getVert n) := by
  have hcard : (L.branch j).card = 5 := by
    rw [branch_some j p hp, List.toFinset_card_of_nodup p.simple.support_nodup,
      SimpleGraph.Walk.length_support]
    change p.length + 1 = 5
    omega
  have heq : G.neighborFinset s ∩ L.branch j = L.branch j :=
    Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by omega)
  have hm : p.walk.getVert n ∈ G.neighborFinset s ∩ L.branch j := heq.symm ▸ position_mem_branch j p hp n
  exact (G.mem_neighborFinset _ _).mp (Finset.mem_inter.mp hm).1

/-- A missing neighbour on a route with five s-neighbours forces the
six-vertex case. Every other recorded position is an s-neighbour. -/
lemma five_neighbors_missing_one (hupper : bound ≤ 5)
    (j : Fin k) (p : GraphPath G) (hp : L.route j = some p)
    (s : V) (hfive : 5 ≤ (G.neighborFinset s ∩ L.branch j).card)
    (n : ℕ) (hn : n ≤ p.length) (hnot : ¬ G.Adj s (p.walk.getVert n)) :
    p.length = 5 ∧ ∀ m : ℕ, m ≤ p.length → m ≠ n → G.Adj s (p.walk.getVert m) := by
  let u := p.walk.getVert n
  have hu : u ∈ L.branch j := position_mem_branch j p hp n
  have hsub : G.neighborFinset s ∩ L.branch j ⊆ (L.branch j).erase u := by
    intro x hx
    obtain ⟨hxN, hxB⟩ := Finset.mem_inter.mp hx
    exact Finset.mem_erase.mpr ⟨fun he => hnot (show G.Adj s u from he ▸ (G.mem_neighborFinset _ _).mp hxN), hxB⟩
  have hcard : (L.branch j).card = p.length + 1 := by
    rw [branch_some j p hp, List.toFinset_card_of_nodup p.simple.support_nodup,
      SimpleGraph.Walk.length_support]
    rfl
  have herase := Finset.card_erase_add_one hu
  have hle := Finset.card_le_card hsub
  have hlen := L.length j p hp
  have hplen : p.length = 5 := by omega
  have heq : G.neighborFinset s ∩ L.branch j = (L.branch j).erase u :=
    Finset.eq_of_subset_of_card_le hsub (by omega)
  refine ⟨hplen, ?_⟩
  intro m hm hmn
  have hmu : p.walk.getVert m ≠ u := by
    intro he
    exact hmn (p.simple.getVert_injOn hm hn he)
  have hmB : p.walk.getVert m ∈ (L.branch j).erase u :=
    Finset.mem_erase.mpr ⟨hmu, position_mem_branch j p hp m⟩
  have hmN := Finset.mem_inter.mp (heq.symm ▸ hmB)
  exact (G.mem_neighborFinset _ _).mp hmN.1

end HadwigerConstant.Linkage.ThomasWollan.Partial
