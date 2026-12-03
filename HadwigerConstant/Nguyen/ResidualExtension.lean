import HadwigerConstant.Nguyen.IndependentPieceExtension
import HadwigerConstant.Nguyen.PaletteRepresentatives

/-!
# Actual extensions on residual classes

The maximal family is chosen from positive t_i indices. This makes the
zero classes disjoint from the family even when an auxiliary residual
class is empty, without adding isolated vertices to the graph.
-/

namespace HadwigerConstant.Nguyen

open Graph Extraction
open scoped BigOperators Classical

noncomputable section

universe u v
variable {V : Type u} [DecidableEq V] {I : Type v} [Fintype I] [DecidableEq I]

/-- A joint actual colouring of selected residual classes with the
specified total new-colour budget. -/
structure ResidualExtension (G : SimpleGraph V) (C : Finset ℕ) (F : V → Finset ℕ)
    (B : Finset V) (base : V → ℕ) (X : I → Finset V) (t : I → ℕ) (S : Finset I) where
  colour : V → ℕ
  proper : IsPartialColoring G (fun _ => C) (B ∪ S.biUnion X) colour
  base_fixed : ∀ x ∈ B, colour x = base x
  forbidden : ∀ x ∈ S.biUnion X, colour x ∉ F x
  colour_bound : ((S.biUnion X).image colour).card ≤ ∑ i ∈ S, t i

omit [Fintype I] [DecidableEq I] in
/-- The empty selected family is genuinely feasible with zero new colours. -/
theorem empty_residual_extension (G : SimpleGraph V) (C : Finset ℕ) (F : V → Finset ℕ)
    (B : Finset V) (base : V → ℕ) (X : I → Finset V) (t : I → ℕ)
    (hbase : IsPartialColoring G (fun _ => C) B base) :
    Nonempty (ResidualExtension G C F B base X t ∅) := by
  exact ⟨⟨base, by simpa using hbase, fun _ _ => rfl, by simp, by simp⟩⟩

/-- Actual finite maximisation, rather than an assumed maximal family. -/
theorem exists_maximal_residual_extension (G : SimpleGraph V) (C : Finset ℕ)
    (F : V → Finset ℕ) (B : Finset V) (base : V → ℕ) (X : I → Finset V) (t : I → ℕ)
    (hbase : IsPartialColoring G (fun _ => C) B base) :
    ∃ S : Finset I, (∀ i ∈ S, 0 < t i) ∧
      Nonempty (ResidualExtension G C F B base X t S) ∧
      ∀ J : Finset I, (∀ i ∈ J, 0 < t i) →
        Nonempty (ResidualExtension G C F B base X t J) → J.card ≤ S.card := by
  let candidates := Finset.univ.powerset.filter (fun S : Finset I =>
    (∀ i ∈ S, 0 < t i) ∧ Nonempty (ResidualExtension G C F B base X t S))
  have hnonempty : candidates.Nonempty := by
    refine ⟨∅, Finset.mem_filter.mpr ⟨by simp, ?_⟩⟩
    exact ⟨by simp, empty_residual_extension G C F B base X t hbase⟩
  obtain ⟨S, hS, hmax⟩ := candidates.exists_max_image Finset.card hnonempty
  obtain ⟨hpos, hExt⟩ := (Finset.mem_filter.mp hS).2
  refine ⟨S, hpos, hExt, ?_⟩
  intro J hJpos hJExt
  exact hmax J (Finset.mem_filter.mpr ⟨by simp, hJpos, hJExt⟩)

/-- The overlap step in Claim4.8 colours an entire residual class with
at most t colours, while reusing colours already inside its original
independent class. Every old vertex retains its actual colour. -/
theorem extend_residual_class (G : SimpleGraph V) (C : Finset ℕ) (F : V → Finset ℕ)
    (A Piece X : Finset V) (old : V → ℕ) (k t x n : ℕ) (part : Fin n → Finset V)
    (hPiece : G.IsIndepSet (Piece : Set V)) (hX : X ⊆ Piece)
    (hdisjoint : Disjoint A X) (hOld : IsPartialColoring G (fun _ => C) A old)
    (hcount : n = t + 1) (hparts : Pairwise fun i j => Disjoint (part i) (part j))
    (hcover : Finset.univ.biUnion part = X)
    (hfit : ∀ i, forbiddenWeight F (part i) < k)
    (hweight : forbiddenWeight F X ≤ t * k + x)
    (hfree : k ≤ (C \ (A \ Piece).image old).card)
    (hsmall : x < t * ((C \ (A \ Piece).image old).card - k)) :
    ∃ g : V → ℕ, IsPartialColoring G (fun _ => C) (A ∪ X) g ∧
      (∀ v ∈ A, g v = old v) ∧ (∀ v ∈ X, g v ∉ F v) ∧ (X.image g).card ≤ t := by
  let L := C \ (A \ Piece).image old
  let allowed := fun i => allowedPalette L F (part i)
  have hallowed (i : Fin n) : (allowed i).Nonempty :=
    allowedPalette_nonempty L F (part i) ((hfit i).trans_le hfree)
  have hsumWeight : (∑ i, forbiddenWeight F (part i)) = forbiddenWeight F X := by
    rw [forbiddenWeight, ← hcover]
    exact (Finset.sum_biUnion (fun i _ j _ hij => hparts hij)).symm
  have hsum : L.card < ∑ i, (allowed i).card := by
    have h := Finset.sum_le_sum (fun (i : Fin n) (_ : i ∈ Finset.univ) =>
      allowed_card_add_weight_ge L F (part i))
    rw [Finset.sum_add_distrib, hsumWeight] at h
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, hcount] at h
    have hL : L.card - k + k = L.card := Nat.sub_add_cancel hfree
    change x < t * (L.card - k) at hsmall
    nlinarith
  obtain ⟨f, hf, hcolours⟩ := colour_all_saving_one L allowed
    (fun _ => Finset.sdiff_subset) hallowed hsum
  have hsub (i : Fin n) (_ : i ∈ Finset.univ) : part i ⊆ Piece := by
    intro v hv
    exact hX (by rw [← hcover]; exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, hv⟩)
  have hA : A ⊆ (A \ Piece) ∪ Piece := by
    intro v hv
    by_cases h : v ∈ Piece
    · exact Finset.mem_union_right _ h
    · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hv, h⟩)
  obtain ⟨hproper, hold, hforbidden, himage⟩ := paint_independent_piece G C A (A \ Piece) Piece
    Finset.univ part f old F hparts hsub hPiece hA (by simpa only [hcover] using hdisjoint)
    hOld (fun i _ => (allowedPalette_mem (hf i)).1)
    (fun i _ => (allowedPalette_mem (hf i)).2)
  rw [hcover] at hproper hforbidden himage
  refine ⟨paintParts Finset.univ part f old, hproper, hold, hforbidden, ?_⟩
  have hn : Fintype.card (Fin n) - 1 = t := by simp only [Fintype.card_fin, hcount]; omega
  exact himage.trans (by simpa only [hn] using hcolours)

end
end HadwigerConstant.Nguyen
