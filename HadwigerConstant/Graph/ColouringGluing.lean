import HadwigerConstant.Graph.Separation

/-! # Gluing actual ordinary colourings across a vertex separator -/
set_option autoImplicit false
namespace HadwigerConstant.Graph
open scoped Classical
universe u v
variable {V : Type u} [Fintype V] [DecidableEq V] {G : SimpleGraph V}

/-- The two colourings agree at every actual separator vertex. No colour
class identification is inferred from an unlabelled partition. -/
theorem Separation.colourable_of_agreeing {α : Type v} (S : Separation G)
    (cL : (G.induce (S.left : Set V)).Coloring α)
    (cR : (G.induce (S.right : Set V)).Coloring α)
    (hagree : ∀ x (hxL : x ∈ S.left) (hxR : x ∈ S.right), cL ⟨x, hxL⟩ = cR ⟨x, hxR⟩) :
    Nonempty (G.Coloring α) := by
  let f (x : V) : α := if hx : x ∈ S.left then cL ⟨x, hx⟩
    else cR ⟨x, (S.mem_left_or_right x).resolve_left hx⟩
  refine ⟨SimpleGraph.Coloring.mk f ?_⟩
  intro x y hxy he
  by_cases hxL : x ∈ S.left
  · by_cases hyL : y ∈ S.left
    · apply cL.valid (show (G.induce (S.left : Set V)).Adj ⟨x, hxL⟩ ⟨y, hyL⟩ from hxy)
      simpa only [f, dif_pos hxL, dif_pos hyL] using he
    · have hyR := (S.mem_left_or_right y).resolve_left hyL
      by_cases hxR : x ∈ S.right
      · apply cR.valid (show (G.induce (S.right : Set V)).Adj ⟨x, hxR⟩ ⟨y, hyR⟩ from hxy)
        rw [← hagree x hxL hxR]
        simpa only [f, dif_pos hxL, dif_neg hyL] using he
      · exact S.no_cross x hxL hxR y hyR hyL hxy
  · have hxR := (S.mem_left_or_right x).resolve_left hxL
    by_cases hyL : y ∈ S.left
    · by_cases hyR : y ∈ S.right
      · apply cR.valid (show (G.induce (S.right : Set V)).Adj ⟨x, hxR⟩ ⟨y, hyR⟩ from hxy)
        rw [← hagree y hyL hyR]
        simpa only [f, dif_neg hxL, dif_pos hyL] using he
      · exact S.no_cross y hyL hyR x hxR hxL hxy.symm
    · have hyR := (S.mem_left_or_right y).resolve_left hyL
      apply cR.valid (show (G.induce (S.right : Set V)).Adj ⟨x, hxR⟩ ⟨y, hyR⟩ from hxy)
      simpa only [f, dif_neg hxL, dif_neg hyL] using he

end HadwigerConstant.Graph
