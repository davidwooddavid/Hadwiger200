import HadwigerConstant.Linkage.RouteReplacement

/-! # Exact internal-position facts for the short TW route exchanges -/
set_option autoImplicit false
namespace HadwigerConstant.Linkage.ThomasWollan.Partial
open Graph Paths
open scoped Classical
universe u
variable {V : Type u} [DecidableEq V] {G : SimpleGraph V} {k bound : ℕ}
variable {ends : Fin k → Bool → V} {L : Partial G ends bound}

lemma position_mem_branch (j : Fin k) (p : GraphPath G) (hp : L.route j = some p) (n : ℕ) :
    p.walk.getVert n ∈ L.branch j := by
  rw [branch_some j p hp]
  exact List.mem_toFinset.mpr (p.walk.getVert_mem_support n)

lemma position_ne_start (j : Fin k) (p : GraphPath G) (hp : L.route j = some p) (n : ℕ)
    (hn0 : 1 ≤ n) (hn : n ≤ p.length) : p.walk.getVert n ≠ ends j false := by
  intro h
  have hpos : p.walk.getVert n = p.walk.getVert 0 := by
    rw [h, SimpleGraph.Walk.getVert_zero, L.start j p hp]
  have hi : n = 0 := p.simple.getVert_injOn hn (by change 0 ≤ p.length; omega) hpos
  omega

lemma position_ne_finish (j : Fin k) (p : GraphPath G) (hp : L.route j = some p) (n : ℕ)
    (hn : n < p.length) : p.walk.getVert n ≠ ends j true := by
  intro h
  have hpos : p.walk.getVert n = p.walk.getVert p.walk.length := by
    rw [h, SimpleGraph.Walk.getVert_length, L.finish j p hp]
  have hi : n = p.length := p.simple.getVert_injOn (by change n ≤ p.length; omega)
    (by change p.length ≤ p.length; rfl) hpos
  omega

lemma IsMinimum.position_nonadjacent_start (hL : L.IsMinimum)
    (j : Fin k) (p : GraphPath G) (hp : L.route j = some p) (n : ℕ)
    (hn0 : 2 ≤ n) (hn : n ≤ p.length) : ¬ G.Adj (ends j false) (p.walk.getVert n) := by
  have hno := hL.route_chordless j p hp 0 n (by omega) hn (by omega)
  simpa only [SimpleGraph.Walk.getVert_zero, L.start j p hp] using hno

lemma IsMinimum.position_nonadjacent_finish (hL : L.IsMinimum)
    (j : Fin k) (p : GraphPath G) (hp : L.route j = some p) (n : ℕ)
    (hn : n + 2 ≤ p.length) : ¬ G.Adj (ends j true) (p.walk.getVert n) := by
  have hno := hL.route_chordless j p hp n p.length (by omega) (by rfl) hn
  have hlast : p.walk.getVert p.length = ends j true := by
    change p.walk.getVert p.walk.length = ends j true
    rw [SimpleGraph.Walk.getVert_length, L.finish j p hp]
  rw [hlast] at hno
  exact fun h => hno h.symm

end HadwigerConstant.Linkage.ThomasWollan.Partial
