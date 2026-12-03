import HadwigerConstant.Nguyen.Templates
import HadwigerConstant.Nguyen.ForbiddenPalette

/-!
# Painting actual independent parts with their assigned colours

The palette choices in Nguyen's reduction are converted here to actual
vertex colourings. Parts are disjoint, each part keeps its assigned colour,
old colours are unchanged and the number of new colours is bounded by the
actual palette image of the part assignments.
-/

namespace HadwigerConstant.Nguyen

open Graph Extraction
open scoped Classical

noncomputable section

universe u v

variable {V : Type u} [DecidableEq V] {I : Type v} [DecidableEq I]

/-- Assign the chosen part colour on the actual union of the selected parts. -/
def paintParts (S : Finset I) (Q : I → Finset V) (f : I → ℕ) (old : V → ℕ) (x : V) : ℕ :=
  if h : x ∈ S.biUnion Q then f (Finset.mem_biUnion.mp h).choose else old x

omit [DecidableEq I] in
/-- Painting preserves every value outside the actual selected union. -/
theorem paintParts_of_not_mem (S : Finset I) (Q : I → Finset V) (f : I → ℕ) (old : V → ℕ)
    (x : V) (hx : x ∉ S.biUnion Q) : paintParts S Q f old x = old x := by
  simp only [paintParts, dif_neg hx]

/-- Disjointness identifies the selected part exactly, so its assigned
colour is used at every one of its vertices. -/
theorem paintParts_on_part (S : Finset I) (Q : I → Finset V) (f : I → ℕ) (old : V → ℕ)
    (hQ : Pairwise fun i j => Disjoint (Q i) (Q j)) (i : I) (hi : i ∈ S)
    (x : V) (hx : x ∈ Q i) : paintParts S Q f old x = f i := by
  have hxU : x ∈ S.biUnion Q := Finset.mem_biUnion.mpr ⟨i, hi, hx⟩
  rw [paintParts, dif_pos hxU]
  let j := (Finset.mem_biUnion.mp hxU).choose
  have hj := (Finset.mem_biUnion.mp hxU).choose_spec
  have hji : j = i := by
    by_contra hn
    exact Finset.disjoint_left.mp (hQ hn) hj.2 hx
  exact congrArg f hji

/-- The actual vertex-colour image uses only colours assigned to selected parts. -/
theorem paintParts_image_subset (S : Finset I) (Q : I → Finset V) (f : I → ℕ) (old : V → ℕ)
    (hQ : Pairwise fun i j => Disjoint (Q i) (Q j)) :
    (S.biUnion Q).image (paintParts S Q f old) ⊆ S.image f := by
  intro c hc
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hc
  obtain ⟨i, hi, hxi⟩ := Finset.mem_biUnion.mp hx
  exact Finset.mem_image.mpr ⟨i, hi, (paintParts_on_part S Q f old hQ i hi x hxi).symm⟩

/-- Colouring independent selected parts gives a literal proper extension
whenever every new colour avoids the actual adjacent old colours. -/
theorem paintParts_partial (G : SimpleGraph V) (C : Finset ℕ) (A : Finset V)
    (S : Finset I) (Q : I → Finset V) (f : I → ℕ) (old : V → ℕ)
    (hQ : Pairwise fun i j => Disjoint (Q i) (Q j))
    (hdisjoint : Disjoint A (S.biUnion Q))
    (hIndependent : G.IsIndepSet ((S.biUnion Q : Finset V) : Set V))
    (hOld : IsPartialColoring G (fun _ => C) A old)
    (hPalette : ∀ i ∈ S, f i ∈ C)
    (hSafe : ∀ i ∈ S, ∀ x ∈ Q i, ∀ y ∈ A, G.Adj x y → f i ≠ old y) :
    IsPartialColoring G (fun _ => C) (A ∪ S.biUnion Q) (paintParts S Q f old) ∧
      ∀ x ∈ A, paintParts S Q f old x = old x := by
  have hold (x : V) (hx : x ∈ A) : paintParts S Q f old x = old x :=
    paintParts_of_not_mem S Q f old x (Finset.disjoint_left.mp hdisjoint hx)
  have hnew (x : V) (hx : x ∈ S.biUnion Q) :
      ∃ i ∈ S, x ∈ Q i ∧ paintParts S Q f old x = f i := by
    obtain ⟨i, hi, hxi⟩ := Finset.mem_biUnion.mp hx
    exact ⟨i, hi, hxi, paintParts_on_part S Q f old hQ i hi x hxi⟩
  refine ⟨⟨?_, ?_⟩, hold⟩
  · intro x hx
    rcases Finset.mem_union.mp hx with hxA | hxN
    · rw [hold x hxA]
      exact hOld.1 x hxA
    · obtain ⟨i, hi, _, heq⟩ := hnew x hxN
      rw [heq]
      exact hPalette i hi
  · intro x hx y hy hxy heq
    by_cases hxN : x ∈ S.biUnion Q
    · by_cases hyN : y ∈ S.biUnion Q
      · exact (G.isIndepSet_iff.mp hIndependent) hxN hyN hxy.ne hxy
      · have hyA : y ∈ A := (Finset.mem_union.mp hy).resolve_right hyN
        obtain ⟨i, hi, hxi, hcolour⟩ := hnew x hxN
        apply hSafe i hi x hxi y hyA hxy
        simpa only [hcolour, hold y hyA] using heq
    · have hxA : x ∈ A := (Finset.mem_union.mp hx).resolve_right hxN
      by_cases hyN : y ∈ S.biUnion Q
      · obtain ⟨i, hi, hyi, hcolour⟩ := hnew y hyN
        apply hSafe i hi y hyi x hxA hxy.symm
        simpa only [hcolour, hold x hxA] using heq.symm
      · have hyA : y ∈ A := (Finset.mem_union.mp hy).resolve_right hyN
        apply hOld.2 x hxA y hyA hxy
        simpa only [hold x hxA, hold y hyA] using heq

end

end HadwigerConstant.Nguyen
