import HadwigerConstant.Linkage.SwapCounts

/-! # The internal vertex and exact length forced by a minimum exchange -/
set_option autoImplicit false
namespace HadwigerConstant.Linkage.ThomasWollan.Partial
open Graph Paths
open scoped Classical
universe u
variable {V : Type u} [DecidableEq V] {G : SimpleGraph V} {k bound : ℕ}
variable {ends : Fin k → Bool → V} {L : Partial G ends bound}

lemma SwapClean.internal_mem (hL : L.IsMinimum) {i j : Fin k}
    (hi : L.route i = none) {w : G.Walk (ends i false) (ends i true)}
    (hclean : L.SwapClean i j w) (hlen : w.length ≤ bound) :
    ∃ u, u ∈ w.support ∧ u ∈ L.branch j ∧ u ≠ ends j false ∧ u ≠ ends j true := by
  by_contra h
  apply hL.no_external_walk i hi w hlen
  intro x hx hxL
  rcases hclean x hx hxL with hs | ht | hint
  · exact Or.inl hs
  · exact Or.inr ht
  · exact (h ⟨x, hx, hint⟩).elim

lemma IsMinimum.swap_walk_length_eq (hL : L.IsMinimum)
    (hinj : Function.Injective (Function.uncurry ends))
    (i j : Fin k) (hij : i ≠ j) (hi : L.route i = none)
    (p : GraphPath G) (hp : L.route j = some p)
    (w : G.Walk (ends i false) (ends i true)) (hlen : w.length ≤ p.length)
    (hclean : L.SwapClean i j w) : w.length = p.length := by
  obtain ⟨hw, K, hK, horder, hKi, hKj, hother⟩ := hL.swap_walk hinj i j hij hi p hp w hlen hclean
  have hc := swap_order_identity hinj hij hi p
    (⟨ends i false, ends i true, w, hw⟩ : GraphPath G) hp hKi hKj hother
  change K.order + p.length = L.order + w.length at hc
  omega

end HadwigerConstant.Linkage.ThomasWollan.Partial
