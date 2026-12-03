import HadwigerConstant.Probability.FiniteHoeffding
import HadwigerConstant.Probability.ProductReindex

/-!
# A common squared-sensitivity budget

Paper `sg:concentration` uses one upper bound on the sum of squared coordinate
sensitivities for both its basic graph observables and conditional allocation.
Increasing a valid sub-Gaussian MGF proxy preserves the exact centred MGF
inequality. The tail statements below keep the actual finite event law.
-/

namespace HadwigerConstant.Probability

open scoped Classical

noncomputable section

universe u v

/-- Increasing the squared-sensitivity budget in paper `sg:concentration`
preserves the exact centred MGF bound. -/
theorem expect_exp_centered_budget_mono {α : Type u} [Fintype α]
    (P : PMF α) (F : α → ℝ) (C B : ℝ) (hCB : C ≤ B)
    (hmgf : ∀ t : ℝ, expect P (fun a => Real.exp (t * (F a - expect P F))) ≤
      Real.exp (C * t ^ 2 / 2)) (t : ℝ) :
    expect P (fun a => Real.exp (t * (F a - expect P F))) ≤ Real.exp (B * t ^ 2 / 2) := by
  apply (hmgf t).trans
  apply Real.exp_le_exp.mpr
  nlinarith [mul_le_mul_of_nonneg_right hCB (sq_nonneg t)]

/-- A real common MGF budget gives the actual finite two-sided tail estimate
used throughout paper `sg:concentration`. -/
theorem pmf_tail_of_centered_mgf_budget {α : Type u} [Fintype α]
    (P : PMF α) (F : α → ℝ) (B : ℝ) (hB : 0 ≤ B)
    (hmgf : ∀ t : ℝ, expect P (fun a => Real.exp (t * (F a - expect P F))) ≤
      Real.exp (B * t ^ 2 / 2)) (s : ℝ) (hs : 0 ≤ s) :
    (P.toOuterMeasure {a | s ≤ |F a - expect P F|}).toReal ≤
      2 * Real.exp (-s ^ 2 / (2 * B)) := by
  letI : MeasurableSpace α := ⊤
  let C : NNReal := ⟨B, hB⟩
  have h := measure_abs_centered_le_of_mgf P F C hmgf s hs
  rw [MeasureTheory.measureReal_def] at h
  have hmeas : MeasurableSet {a | s ≤ |F a - expect P F|} := by trivial
  rw [PMF.toMeasure_apply_eq_toOuterMeasure_apply _ hmeas] at h
  exact h

/-- The finite product form of the common-budget concentration calculation
in paper `sg:concentration`. -/
theorem bounded_differences_pmf_of_budget
    {ι : Type v} [Fintype ι] [DecidableEq ι] {A : ι → Type u} [∀ i, Fintype (A i)]
    (p : ∀ i, PMF (A i)) (F : (∀ i, A i) → ℝ) (b : ι → ℝ)
    (hb : ∀ i, 0 ≤ b i) (hF : BoundedDifferences F b)
    (B : ℝ) (hB : 0 ≤ B) (hbudget : (∑ i, (b i) ^ 2) ≤ B) (s : ℝ) (hs : 0 ≤ s) :
    ((productPMF p).toOuterMeasure {a | s ≤ |F a - expect (productPMF p) F|}).toReal ≤
      2 * Real.exp (-s ^ 2 / (2 * B)) :=
  pmf_tail_of_centered_mgf_budget _ F B hB
    (expect_exp_centered_budget_mono _ F _ B hbudget
      (expect_exp_centered_product_le_fintype p F b hb hF)) s hs

end

end HadwigerConstant.Probability
