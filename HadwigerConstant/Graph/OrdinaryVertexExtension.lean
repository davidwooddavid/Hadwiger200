import HadwigerConstant.Graph.OrdinaryDeletion

/-! # The one-vertex ordinary-colouring extension used in10.2 -/

set_option autoImplicit false
namespace HadwigerConstant.Graph
open scoped Classical
universe u
variable {V : Type u} [Fintype V] [DecidableEq V] {G : SimpleGraph V}

/-- A vertex with fewer neighbours than available colours can be added
back to any colouring of the remaining induced graph. -/
theorem colorable_extend_vertex (v : V) {n : ℕ}
    (h : (G.induce {x | x ≠ v}).Colorable n) (hd : G.degree v < n) : G.Colorable n := by
  obtain ⟨c⟩ := h
  have hn (x : G.neighborFinset v) : x.val ≠ v :=
    ((G.mem_neighborFinset v x.val).mp x.property).ne.symm
  let forbidden : Finset (Fin n) := (G.neighborFinset v).attach.image (fun x => c ⟨x.val, hn x⟩)
  have hForbidden : forbidden.card ≤ G.degree v := by
    exact Finset.card_image_le.trans (by simp)
  have hCard : forbidden.card < (Finset.univ : Finset (Fin n)).card := by simpa using hForbidden.trans_lt hd
  obtain ⟨colour, _hc, hcNot⟩ := Finset.exists_mem_notMem_of_card_lt_card hCard
  have hMem (x : {x : V // x ≠ v}) (hx : G.Adj v x.val) : c x ∈ forbidden := by
    have hxN : x.val ∈ G.neighborFinset v := (G.mem_neighborFinset v x.val).mpr hx
    exact Finset.mem_image.mpr ⟨⟨x.val, hxN⟩, Finset.mem_attach _ _, rfl⟩
  let colourAll (x : V) := if hx : x = v then colour else c ⟨x, hx⟩
  refine ⟨SimpleGraph.Coloring.mk colourAll ?_⟩
  intro x y hxy he
  by_cases hx : x = v
  · by_cases hy : y = v
    · exact hxy.ne (hx.trans hy.symm)
    · have heq : colour = c ⟨y, hy⟩ := by simpa only [colourAll, dif_pos hx, dif_neg hy] using he
      exact hcNot (heq ▸ hMem ⟨y, hy⟩ (hx ▸ hxy))
  · by_cases hy : y = v
    · have heq : c ⟨x, hx⟩ = colour := by simpa only [colourAll, dif_neg hx, dif_pos hy] using he
      exact hcNot (heq ▸ hMem ⟨x, hx⟩ (hy ▸ hxy.symm))
    · apply c.valid (show (G.induce {x | x ≠ v}).Adj ⟨x, hx⟩ ⟨y, hy⟩ from hxy)
      simpa only [colourAll, dif_neg hx, dif_neg hy] using he

assert_no_sorry colorable_extend_vertex
#print axioms colorable_extend_vertex
end HadwigerConstant.Graph
