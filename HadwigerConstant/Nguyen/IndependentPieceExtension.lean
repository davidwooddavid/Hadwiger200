import HadwigerConstant.Nguyen.PaintParts

/-!
# Extending within one original independent colour class

The reduction may reuse colours already assigned inside the same original
independent class. Only colours used on the old base outside that class
must be avoided. This lemma supplies the literal proper vertex colouring,
its exact old values, its forbidden avoidance and its actual colour count.
-/

namespace HadwigerConstant.Nguyen

open Graph Extraction
open scoped Classical

noncomputable section

universe u v

variable {V : Type u} [DecidableEq V] {I : Type v} [DecidableEq I]

/-- The actual painting step inside Nguyen's current independent class.
The old coloured domain may already contain part of the current class.
Every other old coloured vertex lies in the fixed base B. -/
theorem paint_independent_piece (G : SimpleGraph V) (C : Finset ℕ)
    (A B Piece : Finset V) (S : Finset I) (Q : I → Finset V) (f : I → ℕ)
    (old : V → ℕ) (F : V → Finset ℕ)
    (hQ : Pairwise fun i j => Disjoint (Q i) (Q j))
    (hsub : ∀ i ∈ S, Q i ⊆ Piece)
    (hPiece : G.IsIndepSet (Piece : Set V)) (hA : A ⊆ B ∪ Piece)
    (hdisjoint : Disjoint A (S.biUnion Q))
    (hOld : IsPartialColoring G (fun _ => C) A old)
    (hFree : ∀ i ∈ S, f i ∈ C \ B.image old)
    (hForbidden : ∀ i ∈ S, ∀ x ∈ Q i, f i ∉ F x) :
    IsPartialColoring G (fun _ => C) (A ∪ S.biUnion Q) (paintParts S Q f old) ∧
      (∀ x ∈ A, paintParts S Q f old x = old x) ∧
      (∀ x ∈ S.biUnion Q, paintParts S Q f old x ∉ F x) ∧
      ((S.biUnion Q).image (paintParts S Q f old)).card ≤ (S.image f).card := by
  have hUnionSub : S.biUnion Q ⊆ Piece := by
    intro x hx
    obtain ⟨i, hi, hxi⟩ := Finset.mem_biUnion.mp hx
    exact hsub i hi hxi
  have hUnionIndependent : G.IsIndepSet ((S.biUnion Q : Finset V) : Set V) := by
    apply G.isIndepSet_iff.mpr
    intro x hx y hy hne
    exact (G.isIndepSet_iff.mp hPiece) (hUnionSub hx) (hUnionSub hy) hne
  have hPalette (i : I) (hi : i ∈ S) : f i ∈ C := (Finset.mem_sdiff.mp (hFree i hi)).1
  have hSafe : ∀ i ∈ S, ∀ x ∈ Q i, ∀ y ∈ A, G.Adj x y → f i ≠ old y := by
    intro i hi x hx y hy hAdj heq
    rcases Finset.mem_union.mp (hA hy) with hyB | hyPiece
    · have hnot := (Finset.mem_sdiff.mp (hFree i hi)).2
      exact hnot (Finset.mem_image.mpr ⟨y, hyB, heq.symm⟩)
    · exact (G.isIndepSet_iff.mp hPiece) (hsub i hi hx) hyPiece hAdj.ne hAdj
  obtain ⟨hproper, hold⟩ := paintParts_partial G C A S Q f old hQ hdisjoint hUnionIndependent
    hOld hPalette hSafe
  refine ⟨hproper, hold, ?_, Finset.card_le_card (paintParts_image_subset S Q f old hQ)⟩
  intro x hx
  obtain ⟨i, hi, hxi⟩ := Finset.mem_biUnion.mp hx
  rw [paintParts_on_part S Q f old hQ i hi x hxi]
  exact hForbidden i hi x hxi

end

end HadwigerConstant.Nguyen
