import HadwigerConstant.Graph.RationalFractionalColoring
import HadwigerConstant.Graph.CliqueBlowup
import HadwigerConstant.Combinatorics.CommonDenominator

/-!
# Rational fractional colourings give multiple colourings

This is the reverse construction in paper `sg:localisation`. Every independent
set receives its own palette whose cardinality is the cleared rational weight.
The palettes are disjoint because the independent set is part of every colour's
index. Adjacent vertices therefore have disjoint available colours. The checked
clique-blow-up correspondence assigns distinct available colours to all copies.
-/

namespace HadwigerConstant.Graph

open scoped BigOperators Classical

noncomputable section

universe u

variable {V : Type u} [Fintype V] {G : SimpleGraph V}

/-- The private palette belonging to each independent set in `sg:localisation`. -/
abbrev IndependentPalette (a : Finset V → ℕ) := Σ I : Finset V, Fin (a I)

/-- All colours available at one vertex in the reverse construction of `sg:localisation`. -/
def independentSetPalette (a : Finset V → ℕ) (x : V) : Finset (IndependentPalette a) :=
  Finset.univ.sigma (fun I => if x ∈ I then Finset.univ else ∅)

/-- A colour is available exactly at the vertices of its indexed independent set
in paper `sg:localisation`. -/
theorem mem_independentSetPalette (a : Finset V → ℕ) (x : V) (c : IndependentPalette a) :
    c ∈ independentSetPalette a x ↔ x ∈ c.1 := by
  rcases c with ⟨I, i⟩
  by_cases hx : x ∈ I <;> simp [independentSetPalette, hx]

/-- Available-palette cardinality is the cleared vertex coverage in `sg:localisation`. -/
theorem card_independentSetPalette (a : Finset V → ℕ) (x : V) :
    (independentSetPalette a x).card = ∑ I : Finset V, if x ∈ I then a I else 0 := by
  rw [independentSetPalette, Finset.card_sigma]
  apply Finset.sum_congr rfl
  intro I _
  by_cases hx : x ∈ I <;> simp [hx]

/-- Clearing every rational weight gives enough available colours at each vertex
in paper `sg:localisation`. -/
theorem RationalFractionalColoring.cleared_coverage (c : RationalFractionalColoring G)
    (m : ℕ) (a : Finset V → ℕ) (ha : ∀ I, (a I : ℚ) = (m : ℚ) * c.weight I) (x : V) :
    m ≤ ∑ I : Finset V, if x ∈ I then a I else 0 := by
  have hcover : (m : ℚ) ≤ ∑ I : Finset V, if x ∈ I then (a I : ℚ) else 0 := by
    calc
      (m : ℚ) = (m : ℚ) * 1 := by ring
      _ ≤ (m : ℚ) * ∑ I : Finset V, if x ∈ I then c.weight I else 0 :=
        mul_le_mul_of_nonneg_left (c.cover x) (Nat.cast_nonneg m)
      _ = _ := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro I _
        by_cases hx : x ∈ I <;> simp [hx, ha I]
  exact_mod_cast hcover

/-- The exact natural palettes obtained from cleared rational weights in `sg:localisation`. -/
def RationalFractionalColoring.toMultipleColoring (c : RationalFractionalColoring G)
    (m : ℕ) (a : Finset V → ℕ) (ha : ∀ I, (a I : ℚ) = (m : ℚ) * c.weight I) :
    MultipleColoring G m (IndependentPalette a) where
  palette := independentSetPalette a
  card_ge x := by rw [card_independentSetPalette]; exact c.cleared_coverage m a ha x
  adj_disjoint := by
    intro x y hxy
    apply Finset.disjoint_left.mpr
    intro colour hx hy
    have hxI := (mem_independentSetPalette a x colour).mp hx
    have hyI := (mem_independentSetPalette a y colour).mp hy
    have hI : G.IsIndepSet (colour.1 : Set V) := by
      by_contra hnot
      have hzero : (a colour.1 : ℚ) = 0 := by rw [ha, c.off_independent colour.1 hnot]; simp
      have hzeroNat : a colour.1 = 0 := by exact_mod_cast hzero
      have hlt := colour.2.isLt
      omega
    exact hI hxI hyI hxy.ne hxy

/-- The number of colours equals the sum of cleared weights in paper `sg:localisation`. -/
theorem card_independentPalette (a : Finset V → ℕ) :
    Fintype.card (IndependentPalette a) = ∑ I : Finset V, a I := by
  simp [IndependentPalette, Fintype.card_sigma]

/-- The exact total-palette equality in paper `sg:localisation`, over the rationals. -/
theorem RationalFractionalColoring.cleared_total (c : RationalFractionalColoring G)
    (m : ℕ) (a : Finset V → ℕ) (ha : ∀ I, (a I : ℚ) = (m : ℚ) * c.weight I) :
    (Fintype.card (IndependentPalette a) : ℚ) = (m : ℚ) * c.total := by
  rw [card_independentPalette, Nat.cast_sum, RationalFractionalColoring.total, Finset.mul_sum]
  exact Finset.sum_congr rfl (fun I _ => ha I)

/-- Every cleared rational fractional colouring gives the actual blow-up colouring
and the exact palette size asserted in paper `sg:localisation`. -/
theorem RationalFractionalColoring.blowup_colorable_of_cleared (c : RationalFractionalColoring G)
    (m : ℕ) (a : Finset V → ℕ) (ha : ∀ I, (a I : ℚ) = (m : ℚ) * c.weight I) :
    (cliqueBlowup G m).Colorable (∑ I : Finset V, a I) := by
  simpa only [card_independentPalette] using (c.toMultipleColoring m a ha).blowup_colorable

end

end HadwigerConstant.Graph
