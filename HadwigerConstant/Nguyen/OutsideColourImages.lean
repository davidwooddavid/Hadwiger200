import HadwigerConstant.Nguyen.TemplateBudgets

/-! # Colour counts outside one original independent class -/

namespace HadwigerConstant.Nguyen

open scoped BigOperators Classical

noncomputable section

universe u v
variable {V : Type u} [DecidableEq V] {I : Type v} [DecidableEq I]

/-- The contribution of a class contained in Piece disappears when
colours outside Piece are counted. All remaining colours are actual
images of the old base and the other indexed parts. -/
theorem outside_component_image_card_le
    (A Piece : Finset V) (S : Finset I) (Z : I → Finset V)
    (g : V → ℕ) (q : I → ℕ) (i : I) (hZi : Z i ⊆ Piece)
    (hcount : ∀ j ∈ S, ((Z j).image g).card ≤ q j) :
    (((A ∪ S.biUnion Z) \ Piece).image g).card ≤
      (A \ Piece).card + ∑ j ∈ S.erase i, q j := by
  have hsub : (A ∪ S.biUnion Z) \ Piece ⊆
      (A \ Piece) ∪ (S.erase i).biUnion Z := by
    intro x hx
    obtain ⟨hxUnion, hxPiece⟩ := Finset.mem_sdiff.mp hx
    rcases Finset.mem_union.mp hxUnion with hxA | hxZ
    · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hxA, hxPiece⟩)
    · obtain ⟨j, hj, hxj⟩ := Finset.mem_biUnion.mp hxZ
      have hji : j ≠ i := by intro h; subst j; exact hxPiece (hZi hxj)
      exact Finset.mem_union_right _
        (Finset.mem_biUnion.mpr ⟨j, Finset.mem_erase.mpr ⟨hji, hj⟩, hxj⟩)
  exact (Finset.card_le_card (Finset.image_subset_image hsub)).trans
    (image_union_parts_card_le (A \ Piece) (S.erase i) Z g q
      (fun j hj => hcount j (Finset.mem_erase.mp hj).2))

omit [DecidableEq I] in
/-- Extending a partial colouring adds at most the colour count of the
new vertices to the old colour count outside any fixed original class. -/
theorem outside_extension_image_card_le
    (A N Piece : Finset V) (old g : V → ℕ) (hold : ∀ x ∈ A, g x = old x) :
    (((A ∪ N) \ Piece).image g).card ≤
      ((A \ Piece).image old).card + (N.image g).card := by
  have hsub : (A ∪ N) \ Piece ⊆ (A \ Piece) ∪ N := by
    intro x hx
    obtain ⟨hxUnion, hxPiece⟩ := Finset.mem_sdiff.mp hx
    rcases Finset.mem_union.mp hxUnion with hxA | hxN
    · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hxA, hxPiece⟩)
    · exact Finset.mem_union_right _ hxN
  have himage : (A \ Piece).image g = (A \ Piece).image old :=
    Finset.image_congr (fun x hx => hold x (Finset.mem_sdiff.mp hx).1)
  have hcard := Finset.card_le_card (Finset.image_subset_image (f := g) hsub)
  rw [Finset.image_union, himage] at hcard
  exact hcard.trans (Finset.card_union_le _ _)

end
end HadwigerConstant.Nguyen
