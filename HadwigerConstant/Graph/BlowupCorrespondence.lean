import HadwigerConstant.Graph.BlowupFractionalColoring
import HadwigerConstant.Graph.RationalMultipleColoring

/-!
# One blow-up scale for finitely many fractional colourings

Paper `sg:localisation` needs one arbitrarily large common multiple of the
denominators of all optimal rational leaf colourings. The theorems below clear
all such denominators simultaneously, construct the actual finite palettes,
and combine the two colouring constructions to give exact chromatic equality
at every positive multiple of the one common denominator. No asymptotic
limit or rational approximation is substituted for the paper's construction.
-/

namespace HadwigerConstant.Graph

open scoped BigOperators Classical

noncomputable section

universe u v

variable {V : Type u} [Fintype V] {G : SimpleGraph V}

/-- A cleared rational fractional colouring gives the real numerical upper bound
for the clique blow-up asserted in paper `sg:localisation`. -/
theorem RationalFractionalColoring.blowup_chromaticNumber_le_of_cleared
    (c : RationalFractionalColoring G) (m : ℕ)
    (a : Finset V → ℕ) (ha : ∀ I, (a I : ℚ) = (m : ℚ) * c.weight I) :
    (chromaticNumberNat (cliqueBlowup G m) : ℝ) ≤ (m : ℝ) * (c.total : ℝ) := by
  have hχ : chromaticNumberNat (cliqueBlowup G m) ≤ ∑ I : Finset V, a I :=
    chromaticNumberNat_le_iff_colorable.mpr (c.blowup_colorable_of_cleared m a ha)
  have htotalQ : ((∑ I : Finset V, a I : ℕ) : ℚ) = (m : ℚ) * c.total := by
    simpa only [card_independentPalette] using c.cleared_total m a ha
  have htotalR : ((∑ I : Finset V, a I : ℕ) : ℝ) = (m : ℝ) * (c.total : ℝ) := by
    exact_mod_cast htotalQ
  rw [← htotalR]
  exact_mod_cast hχ

/-- One denominator makes all rational fractional colourings in a finite family
available for the exact blow-up construction in paper `sg:localisation`. -/
theorem exists_common_blowup_denominator
    {J : Type v} [Fintype J] (W : J → Type u) [∀ j, Fintype (W j)]
    (H : ∀ j, SimpleGraph (W j)) (c : ∀ j, RationalFractionalColoring (H j)) :
    ∃ D : ℕ, 0 < D ∧ ∀ m : ℕ, D ∣ m →
      ∀ j, (chromaticNumberNat (cliqueBlowup (H j) m) : ℝ) ≤ (m : ℝ) * ((c j).total : ℝ) := by
  let q : (Σ j, Finset (W j)) → ℚ := fun i => (c i.1).weight i.2
  refine ⟨HadwigerConstant.Combinatorics.commonDenominator q,
    HadwigerConstant.Combinatorics.commonDenominator_pos q, ?_⟩
  intro m hm j
  have hclear := HadwigerConstant.Combinatorics.commonDenominator_clears q
    (fun i => (c i.1).nonneg i.2) m hm
  let a : Finset (W j) → ℕ := fun I => (hclear ⟨j, I⟩).choose
  have ha : ∀ I, (a I : ℚ) = (m : ℚ) * (c j).weight I :=
    fun I => (hclear ⟨j, I⟩).choose_spec
  exact (c j).blowup_chromaticNumber_le_of_cleared m a ha

/-- The exact fractional/multiple-colouring equality used in `sg:localisation`
holds simultaneously for a finite family at every positive multiple of one denominator. -/
theorem exists_common_blowup_chromaticNumber_eq
    {J : Type v} [Fintype J] (W : J → Type u) [∀ j, Fintype (W j)]
    (H : ∀ j, SimpleGraph (W j)) :
    ∃ D : ℕ, 0 < D ∧ ∀ m : ℕ, 0 < m → D ∣ m →
      ∀ j, (chromaticNumberNat (cliqueBlowup (H j) m) : ℝ) =
        (m : ℝ) * fractionalChromaticNumber (H j) := by
  let c (j : J) := (exists_optimal_rationalFractionalColoring (H j)).choose
  have hc (j : J) : ((c j).total : ℝ) = fractionalChromaticNumber (H j) :=
    (exists_optimal_rationalFractionalColoring (H j)).choose_spec
  obtain ⟨D, hD, hbound⟩ := exists_common_blowup_denominator W H c
  refine ⟨D, hD, ?_⟩
  intro m hm hDm j
  apply le_antisymm
  · simpa only [hc j] using hbound m hDm j
  · exact mul_fractionalChromaticNumber_le_blowup_chromaticNumber m hm

/-- Paper `sg:localisation`: choose one arbitrarily large positive blow-up scale
that realizes the fractional chromatic numbers of all finitely many leaves. -/
theorem exists_large_common_blowup_chromaticNumber_eq
    {J : Type v} [Fintype J] (W : J → Type u) [∀ j, Fintype (W j)]
    (H : ∀ j, SimpleGraph (W j)) (M : ℕ) :
    ∃ m : ℕ, 0 < m ∧ M ≤ m ∧ ∀ j,
      (chromaticNumberNat (cliqueBlowup (H j) m) : ℝ) =
        (m : ℝ) * fractionalChromaticNumber (H j) := by
  obtain ⟨D, hD, heq⟩ := exists_common_blowup_chromaticNumber_eq W H
  let m := D * (M + 1)
  have hm : 0 < m := Nat.mul_pos hD (Nat.succ_pos M)
  refine ⟨m, hm, ?_, heq m hm (dvd_mul_right _ _)⟩
  dsimp [m]
  nlinarith

end

end HadwigerConstant.Graph
