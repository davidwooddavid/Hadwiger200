import HadwigerConstant.Probability.ProductReindex
import HadwigerConstant.Probability.FiniteIndexAzuma

/-!
# Independent sample and allocation-seed blocks

Paper `sg:concentration` combines original independent-set samples with fresh
independent finite allocation seeds. The two families may have different
outcome types. This file exposes one full block and averages the other, using
the checked finite-coordinate MGF theorem inside each block. The resulting
variance proxy is the sum of the two exact squared-sensitivity budgets.
-/

namespace HadwigerConstant.Probability

open scoped BigOperators Classical

noncomputable section

set_option maxHeartbeats 800000

universe u v w z

/-- The centred MGF for the exact independent sample/seed pair law used
by the conditional allocation argument of paper `sg:concentration`. -/
theorem expect_exp_centered_pair_products_le
    {ι : Type w} {J : Type z} [Fintype ι] [Fintype J] [DecidableEq ι] [DecidableEq J]
    {A : ι → Type u} {B : J → Type v} [∀ i, Fintype (A i)] [∀ j, Fintype (B j)]
    (p : ∀ i, PMF (A i)) (q : ∀ j, PMF (B j))
    (F : (∀ i, A i) × (∀ j, B j) → ℝ) (b : ι → ℝ) (c : J → ℝ)
    (hb : ∀ i, 0 ≤ b i) (hc : ∀ j, 0 ≤ c j)
    (hA : ∀ d : ∀ j, B j, BoundedDifferences (fun a => F (a, d)) b)
    (hB : ∀ a : ∀ i, A i, BoundedDifferences (fun d => F (a, d)) c) (t : ℝ) :
    expect (pairPMF (productPMF p) (productPMF q))
      (fun a => Real.exp (t * (F a - expect (pairPMF (productPMF p) (productPMF q)) F))) ≤
      Real.exp (((∑ i, (b i) ^ 2) + ∑ j, (c j) ^ 2) * t ^ 2 / 2) := by
  let g (a : ∀ i, A i) := expect (productPMF q) (fun d => F (a, d))
  have hg : BoundedDifferences g b := by
    intro i a a' hagree
    apply abs_expect_sub_le
    intro d
    exact hA d i a a' hagree
  have hmean : expect (pairPMF (productPMF p) (productPMF q)) F = expect (productPMF p) g :=
    expect_pairPMF _ _ F
  have hinner (a : ∀ i, A i) :
      expect (productPMF q) (fun d => Real.exp
        (t * (F (a, d) - expect (pairPMF (productPMF p) (productPMF q)) F))) ≤
      Real.exp ((∑ j, (c j) ^ 2) * t ^ 2 / 2) *
        Real.exp (t * (g a - expect (pairPMF (productPMF p) (productPMF q)) F)) := by
    calc
      _ = expect (productPMF q) (fun d => Real.exp (t * (F (a, d) - g a))) *
          Real.exp (t * (g a - expect (pairPMF (productPMF p) (productPMF q)) F)) := by
        rw [← expect_mul_const]
        apply Finset.sum_congr rfl
        intro d _
        congr 1
        dsimp only
        rw [← Real.exp_add]
        congr 1
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (expect_exp_centered_product_le_fintype q (fun d => F (a, d)) c hc (hB a) t)
        (Real.exp_pos _).le
  calc
    _ = expect (productPMF p) (fun a => expect (productPMF q) (fun d => Real.exp
        (t * (F (a, d) - expect (pairPMF (productPMF p) (productPMF q)) F)))) :=
      expect_pairPMF _ _ _
    _ ≤ expect (productPMF p) (fun a =>
        Real.exp ((∑ j, (c j) ^ 2) * t ^ 2 / 2) *
          Real.exp (t * (g a - expect (pairPMF (productPMF p) (productPMF q)) F))) :=
      expect_mono _ _ _ hinner
    _ = Real.exp ((∑ j, (c j) ^ 2) * t ^ 2 / 2) *
        expect (productPMF p) (fun a => Real.exp
          (t * (g a - expect (pairPMF (productPMF p) (productPMF q)) F))) :=
      expect_const_mul _ _ _
    _ ≤ Real.exp ((∑ j, (c j) ^ 2) * t ^ 2 / 2) *
        Real.exp ((∑ i, (b i) ^ 2) * t ^ 2 / 2) := by
      apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
      rw [hmean]
      exact expect_exp_centered_product_le_fintype p g b hb hg t
    _ = _ := by
      rw [← Real.exp_add]
      congr 1
      ring

/-- The exact two-block PMF tail needed for conditional allocation in
paper `sg:concentration`, with its actual conditional-law expectation centre. -/
theorem bounded_differences_pair_products_pmf
    {ι : Type w} {J : Type z} [Fintype ι] [Fintype J] [DecidableEq ι] [DecidableEq J]
    {A : ι → Type u} {B : J → Type v} [∀ i, Fintype (A i)] [∀ j, Fintype (B j)]
    (p : ∀ i, PMF (A i)) (q : ∀ j, PMF (B j))
    (F : (∀ i, A i) × (∀ j, B j) → ℝ) (b : ι → ℝ) (c : J → ℝ)
    (hb : ∀ i, 0 ≤ b i) (hc : ∀ j, 0 ≤ c j)
    (hA : ∀ d : ∀ j, B j, BoundedDifferences (fun a => F (a, d)) b)
    (hB : ∀ a : ∀ i, A i, BoundedDifferences (fun d => F (a, d)) c)
    (s : ℝ) (hs : 0 ≤ s) :
    ((pairPMF (productPMF p) (productPMF q)).toOuterMeasure
      {a | s ≤ |F a - expect (pairPMF (productPMF p) (productPMF q)) F|}).toReal ≤
      2 * Real.exp (-s ^ 2 / (2 * ((∑ i, (b i) ^ 2) + ∑ j, (c j) ^ 2))) := by
  letI : MeasurableSpace ((∀ i, A i) × (∀ j, B j)) := ⊤
  let C : NNReal := ⟨(∑ i, (b i) ^ 2) + ∑ j, (c j) ^ 2,
    add_nonneg (Finset.sum_nonneg (fun i _ => sq_nonneg _))
      (Finset.sum_nonneg (fun j _ => sq_nonneg _))⟩
  have h := measure_abs_centered_le_of_mgf (pairPMF (productPMF p) (productPMF q)) F C
    (expect_exp_centered_pair_products_le p q F b c hb hc hA hB) s hs
  rw [MeasureTheory.measureReal_def] at h
  have hmeas : MeasurableSet
      {a | s ≤ |F a - expect (pairPMF (productPMF p) (productPMF q)) F|} := by trivial
  rw [PMF.toMeasure_apply_eq_toOuterMeasure_apply _ hmeas] at h
  exact h

end

end HadwigerConstant.Probability
