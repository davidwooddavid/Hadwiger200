import HadwigerConstant.ReedSeymour.ShortestSetPath

/-! The source shortest arms are chordless in mathlib's exact walk sense. -/

set_option autoImplicit false
namespace HadwigerConstant.ReedSeymour
open Paths
universe u
variable {V : Type u} {G : SimpleGraph V} {U A B : Set V}

theorem consecutive_edge_mem {a b : V} (p : G.Walk a b) (i : ℕ) (hi : i < p.length) :
    s(p.getVert i, p.getVert (i + 1)) ∈ p.edges := by
  induction p generalizing i with
  | nil => simp at hi
  | @cons a c b hac p ih =>
    cases i with
    | zero => simp [SimpleGraph.Walk.getVert_zero, SimpleGraph.Walk.getVert_cons_succ]
    | succ i =>
      have hi' : i < p.length := by simpa using hi
      simpa only [SimpleGraph.Walk.getVert_cons_succ, SimpleGraph.Walk.edges_cons] using
        List.mem_cons_of_mem s(a,c) (ih i hi')

theorem IsShortestSetPath.chordless {p : GraphPath G}
    (h : IsShortestSetPath (U := U) (A := A) (B := B) p) : p.walk.IsChordless := by
  apply SimpleGraph.Walk.isChordless_iff_forall_mem_edges.mpr
  intro x y hx hy hadj
  obtain ⟨i, hi, hilen⟩ := p.walk.mem_support_iff_exists_getVert.mp hx
  obtain ⟨j, hj, hjlen⟩ := p.walk.mem_support_iff_exists_getVert.mp hy
  have hne : i ≠ j := by
    intro he
    exact hadj.ne (hi.symm.trans ((congrArg p.walk.getVert he).trans hj))
  rw [← hi, ← hj] at hadj ⊢
  rcases lt_or_gt_of_ne hne with hij | hji
  · have he := h.index_adjacent i j hij hjlen hadj
    rw [← he]
    exact consecutive_edge_mem p.walk i (by omega)
  · have he := h.index_adjacent j i hji hilen hadj.symm
    rw [Sym2.eq_swap, ← he]
    exact consecutive_edge_mem p.walk j (by omega)

end HadwigerConstant.ReedSeymour
