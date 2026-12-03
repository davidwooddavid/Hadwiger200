import HadwigerConstant.Linkage.SwapEffects

/-! # The actual short T-side connectors in TW Claim4.10 -/

set_option autoImplicit false
namespace HadwigerConstant.Linkage.ThomasWollan.Partial
open Graph Paths
open scoped Classical
universe u
variable {V : Type u} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {k bound : ℕ}
variable {ends : Fin k → Bool → V} {L : Partial G ends bound}

/-- The one-internal-vertex connector si-u-v-Q-ti from the source. -/
theorem one_internal_connector (L : Partial G ends bound) (i j : Fin k) (v : V)
    (hvT : v ∈ L.side i true) (u : V) (hu : u ∈ L.branch j)
    (hus : u ≠ ends j false) (hut : u ≠ ends j true)
    (hsi : G.Adj (ends i false) u) (huv : G.Adj u v) :
    ∃ w : G.Walk (ends i false) (ends i true), w.length ≤ 4 ∧ L.SwapClean i j w ∧
      ∀ x ∈ w.support, x ∈ L.vertices → x = ends i false ∨ x = ends i true ∨ x = u := by
  obtain ⟨Q, hQlen, hQclean⟩ := L.side_walk i true v hvT
  let w : G.Walk (ends i false) (ends i true) := .cons hsi (.cons huv Q.reverse)
  have hlen : w.length ≤ 4 := by
    simp only [w, SimpleGraph.Walk.length_cons, SimpleGraph.Walk.length_reverse]
    omega
  have hfoot : ∀ x ∈ w.support, x ∈ L.vertices → x = ends i false ∨ x = ends i true ∨ x = u := by
    intro x hx hxL
    simp only [w, SimpleGraph.Walk.support_cons, List.mem_cons, SimpleGraph.Walk.support_reverse,
      List.mem_reverse] at hx
    rcases hx with rfl | rfl | hx
    · exact Or.inl rfl
    · exact Or.inr (Or.inr rfl)
    · exact Or.inr (Or.inl (hQclean x hx hxL))
  refine ⟨w, hlen, ?_, hfoot⟩
  intro x hx hxL
  rcases hfoot x hx hxL with h | h | h
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (h.symm ▸ ⟨hu, hus, hut⟩))

/-- The two-internal-vertex connector si-u'-u-v-Q-ti from the source. -/
theorem two_internal_connector (L : Partial G ends bound) (i j : Fin k) (v : V)
    (hvT : v ∈ L.side i true) (u' u : V) (hu' : u' ∈ L.branch j) (hu : u ∈ L.branch j)
    (hu's : u' ≠ ends j false) (hu't : u' ≠ ends j true)
    (hus : u ≠ ends j false) (hut : u ≠ ends j true)
    (hsi : G.Adj (ends i false) u') (hu'u : G.Adj u' u) (huv : G.Adj u v) :
    ∃ w : G.Walk (ends i false) (ends i true), w.length ≤ 5 ∧ L.SwapClean i j w ∧
      ∀ x ∈ w.support, x ∈ L.vertices → x = ends i false ∨ x = ends i true ∨ x = u' ∨ x = u := by
  obtain ⟨Q, hQlen, hQclean⟩ := L.side_walk i true v hvT
  let w : G.Walk (ends i false) (ends i true) := .cons hsi (.cons hu'u (.cons huv Q.reverse))
  have hlen : w.length ≤ 5 := by
    simp only [w, SimpleGraph.Walk.length_cons, SimpleGraph.Walk.length_reverse]
    omega
  have hfoot : ∀ x ∈ w.support, x ∈ L.vertices →
      x = ends i false ∨ x = ends i true ∨ x = u' ∨ x = u := by
    intro x hx hxL
    simp only [w, SimpleGraph.Walk.support_cons, List.mem_cons, SimpleGraph.Walk.support_reverse,
      List.mem_reverse] at hx
    rcases hx with rfl | rfl | rfl | hx
    · exact Or.inl rfl
    · exact Or.inr (Or.inr (Or.inl rfl))
    · exact Or.inr (Or.inr (Or.inr rfl))
    · exact Or.inr (Or.inl (hQclean x hx hxL))
  refine ⟨w, hlen, ?_, hfoot⟩
  intro x hx hxL
  rcases hfoot x hx hxL with h | h | h | h
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (h.symm ▸ ⟨hu', hu's, hu't⟩))
  · exact Or.inr (Or.inr (h.symm ▸ ⟨hu, hus, hut⟩))

end HadwigerConstant.Linkage.ThomasWollan.Partial
