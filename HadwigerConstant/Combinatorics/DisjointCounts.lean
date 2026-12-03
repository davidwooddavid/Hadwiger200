import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card

/-! # Literal disjoint four-set and six-set counts -/
set_option autoImplicit false
namespace HadwigerConstant.Combinatorics
open scoped Classical
universe u
variable {V : Type u} [Fintype V] [DecidableEq V]

lemma four_disjoint_card_le (A B C D : Finset V)
    (hAB : Disjoint A B) (hAC : Disjoint A C) (hAD : Disjoint A D)
    (hBC : Disjoint B C) (hBD : Disjoint B D) (hCD : Disjoint C D) :
    A.card + B.card + C.card + D.card ≤ Fintype.card V := by
  have hABC : Disjoint (A ∪ B) C := Finset.disjoint_union_left.mpr ⟨hAC, hBC⟩
  have hABCD : Disjoint ((A ∪ B) ∪ C) D := Finset.disjoint_union_left.mpr
    ⟨Finset.disjoint_union_left.mpr ⟨hAD, hBD⟩, hCD⟩
  have hc := Finset.card_le_univ (((A ∪ B) ∪ C) ∪ D)
  rwa [Finset.card_union_of_disjoint hABCD, Finset.card_union_of_disjoint hABC,
    Finset.card_union_of_disjoint hAB] at hc

lemma six_disjoint_card_le (A B C D E F : Finset V)
    (hAB : Disjoint A B) (hAC : Disjoint A C) (hAD : Disjoint A D)
    (hAE : Disjoint A E) (hAF : Disjoint A F)
    (hBC : Disjoint B C) (hBD : Disjoint B D) (hBE : Disjoint B E) (hBF : Disjoint B F)
    (hCD : Disjoint C D) (hCE : Disjoint C E) (hCF : Disjoint C F)
    (hDE : Disjoint D E) (hDF : Disjoint D F) (hEF : Disjoint E F) :
    A.card + B.card + C.card + D.card + E.card + F.card ≤ Fintype.card V := by
  have hABC : Disjoint (A ∪ B) C := Finset.disjoint_union_left.mpr ⟨hAC, hBC⟩
  have hABCD : Disjoint ((A ∪ B) ∪ C) D := Finset.disjoint_union_left.mpr
    ⟨Finset.disjoint_union_left.mpr ⟨hAD, hBD⟩, hCD⟩
  have hABCDE : Disjoint (((A ∪ B) ∪ C) ∪ D) E := by
    simp only [Finset.disjoint_union_left]
    exact ⟨⟨⟨hAE, hBE⟩, hCE⟩, hDE⟩
  have hABCDEF : Disjoint ((((A ∪ B) ∪ C) ∪ D) ∪ E) F := by
    simp only [Finset.disjoint_union_left]
    exact ⟨⟨⟨⟨hAF, hBF⟩, hCF⟩, hDF⟩, hEF⟩
  have hc := Finset.card_le_univ (((((A ∪ B) ∪ C) ∪ D) ∪ E) ∪ F)
  rwa [Finset.card_union_of_disjoint hABCDEF, Finset.card_union_of_disjoint hABCDE,
    Finset.card_union_of_disjoint hABCD, Finset.card_union_of_disjoint hABC,
    Finset.card_union_of_disjoint hAB] at hc

end HadwigerConstant.Combinatorics
