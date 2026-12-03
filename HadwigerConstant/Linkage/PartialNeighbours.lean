import HadwigerConstant.Linkage.PartialReplace
import HadwigerConstant.Linkage.PathShortcut

/-! # Exterior neighbour intervals on a minimum TW partial linkage -/

set_option autoImplicit false
namespace HadwigerConstant.Linkage.ThomasWollan.Partial
open Graph Paths
open scoped Classical
universe u
variable {V : Type u} [DecidableEq V] {G : SimpleGraph V} {k bound : ℕ}
variable {ends : Fin k → Bool → V} {L : Partial G ends bound}

lemma branch_some (i : Fin k) (p : GraphPath G) (hp : L.route i = some p) :
    L.branch i = p.walk.support.toFinset := by
  simp only [branch, hp, routeSupport]

/-- The first assertion of source Claim4.2. Any two neighbour positions
on a resolved path differ by at most two edges. -/
theorem IsMinimum.neighbor_positions_close (hL : L.IsMinimum)
    (i : Fin k) (p : GraphPath G) (hp : L.route i = some p)
    (v : V) (hv : v ∉ L.vertices) (a b : ℕ) (ha : a ≤ p.length) (hb : b ≤ p.length)
    (hva : G.Adj v (p.walk.getVert a)) (hvb : G.Adj v (p.walk.getVert b)) : b ≤ a + 2 := by
  by_contra h
  have hgap : a + 3 ≤ b := by omega
  obtain ⟨q, hqs, hqt, hshort, hqsub⟩ := shorter_two_edge_route p v a b ha hb hgap hva hvb
  have hsub : q.walk.support.toFinset ⊆ insert v (L.branch i) := by
    intro x hx
    have hxq : x ∈ q.vertices := List.mem_toFinset.mp hx
    rcases hqsub hxq with hxp | hxv
    · exact Finset.mem_insert_of_mem ((branch_some i p hp).symm ▸ List.mem_toFinset.mpr hxp)
    · exact Finset.mem_insert.mpr (Or.inl hxv)
  exact (hL.no_shorter_replacement i hp v hv q
    (hqs.trans (L.start i p hp)) (hqt.trans (L.finish i p hp))
    (hshort.le.trans (L.length i p hp)) hsub) hshort

/-- The second assertion of source Claim4.2, counting actual neighbour vertices. -/
theorem IsMinimum.neighborsOn_le_three (hL : L.IsMinimum)
    (i : Fin k) (p : GraphPath G) (hp : L.route i = some p)
    (v : V) (hv : v ∉ L.vertices) : (p.neighborsOn v).card ≤ 3 := by
  by_contra h
  obtain ⟨a, b, ha, hb, hgap, hva, hvb⟩ := p.first_last_neighbors_gap v (by omega)
  have hclose := hL.neighbor_positions_close i p hp v hv a b ha hb hva hvb
  omega

end HadwigerConstant.Linkage.ThomasWollan.Partial
