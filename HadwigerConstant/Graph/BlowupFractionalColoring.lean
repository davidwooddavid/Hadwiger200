import HadwigerConstant.Graph.CliqueBlowup
import HadwigerConstant.Graph.IndexedIndependentWeights
import HadwigerConstant.Graph.FractionalChromaticNumber

/-!
# Projecting blow-up colour classes

This is the forward construction in paper `sg:localisation`. Project each colour
class of a proper clique-blow-up colouring to the original graph and give the
projected independent set weight `1/m`. All classes with the same projection
have their contributions added. Every original vertex belongs to exactly `m`
projected classes, so its fractional coverage is exactly one.
-/

namespace HadwigerConstant.Graph

open scoped BigOperators Classical

noncomputable section

universe u v

variable {V : Type u} {α : Type v} [Fintype V] [Fintype α] {G : SimpleGraph V}

/-- A projected colour class in the forward construction of paper `sg:localisation`. -/
def projectedBlowupClass {m : ℕ} (c : (cliqueBlowup G m).Coloring α) (a : α) : Finset V :=
  Finset.univ.filter (fun x => a ∈ (multipleColoringOfBlowup c).palette x)

omit [Fintype α] in
/-- Projected colour classes are independent, as required in paper `sg:localisation`. -/
theorem projectedBlowupClass_independent {m : ℕ} (c : (cliqueBlowup G m).Coloring α) (a : α) :
    G.IsIndepSet (projectedBlowupClass c a : Set V) := by
  intro x hx y hy _ hxy
  have hxmem : a ∈ (multipleColoringOfBlowup c).palette x := (Finset.mem_filter.mp hx).2
  have hymem : a ∈ (multipleColoringOfBlowup c).palette y := (Finset.mem_filter.mp hy).2
  exact Finset.disjoint_left.mp ((multipleColoringOfBlowup c).adj_disjoint hxy) hxmem hymem

/-- Every projected colour class receives weight `1/m`, with coincident classes
merged by addition, in paper `sg:localisation`. -/
def blowupColoringWeights {m : ℕ} (c : (cliqueBlowup G m).Coloring α) :
    IndependentSetWeights G :=
  IndependentSetWeights.ofIndexed (projectedBlowupClass c) (projectedBlowupClass_independent c)
    (fun _ => 1 / (m : ℝ)) (fun _ => div_nonneg zero_le_one (Nat.cast_nonneg m))

/-- The projected class weights total the number of colours divided by the
blow-up size, as in paper `sg:localisation`. -/
theorem blowupColoringWeights_total {m : ℕ} (c : (cliqueBlowup G m).Coloring α) :
    (blowupColoringWeights c).total = (Fintype.card α : ℝ) / (m : ℝ) := by
  rw [blowupColoringWeights, IndependentSetWeights.total_ofIndexed]
  simp [div_eq_mul_inv]

/-- Every vertex receives exactly one unit of fractional coverage from the
projected classes in paper `sg:localisation`. -/
theorem blowupColoringWeights_marginal {m : ℕ} (hm : 0 < m)
    (c : (cliqueBlowup G m).Coloring α) (x : V) :
    (blowupColoringWeights c).marginal x = 1 := by
  rw [blowupColoringWeights, IndependentSetWeights.marginal_ofIndexed]
  simp only [projectedBlowupClass, Finset.mem_filter, Finset.mem_univ, true_and]
  calc
    (∑ a : α, if a ∈ (multipleColoringOfBlowup c).palette x then 1 / (m : ℝ) else 0) =
        (((multipleColoringOfBlowup c).palette x).card : ℝ) * (1 / (m : ℝ)) := by simp
    _ = 1 := by rw [multipleColoringOfBlowup_card]; field_simp

/-- The actual fractional colouring obtained by projecting a blow-up colouring,
as in paper `sg:localisation`. -/
def fractionalColoringOfBlowup {m : ℕ} (hm : 0 < m) (c : (cliqueBlowup G m).Coloring α) :
    FractionalColoring G where
  weights := blowupColoringWeights c
  cover x := by rw [blowupColoringWeights_marginal hm]

/-- The lower bound for the blow-up chromatic number in paper `sg:localisation`,
first for an arbitrary finite proper colouring. -/
theorem mul_fractionalChromaticNumber_le_card_of_blowup_coloring {m : ℕ} (hm : 0 < m)
    (c : (cliqueBlowup G m).Coloring α) :
    (m : ℝ) * fractionalChromaticNumber G ≤ Fintype.card α := by
  have h := fractionalChromaticNumber_le_total G (fractionalColoringOfBlowup hm c)
  change fractionalChromaticNumber G ≤ (blowupColoringWeights c).total at h
  rw [blowupColoringWeights_total] at h
  have hmpos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  simpa only [mul_comm] using (le_div_iff₀ hmpos).mp h

/-- Paper `sg:localisation`: `χ(G^(m)) ≥ m χ_f(G)` for every positive integer `m`. -/
theorem mul_fractionalChromaticNumber_le_blowup_chromaticNumber (m : ℕ) (hm : 0 < m) :
    (m : ℝ) * fractionalChromaticNumber G ≤ (chromaticNumberNat (cliqueBlowup G m) : ℝ) := by
  obtain ⟨c⟩ := colorable_chromaticNumberNat (cliqueBlowup G m)
  simpa only [Fintype.card_fin] using
    mul_fractionalChromaticNumber_le_card_of_blowup_coloring hm c

end

end HadwigerConstant.Graph
