import HadwigerConstant.Probability.Azuma
import HadwigerConstant.Probability.ProductReindex

/-!
# Bounded differences indexed by copies, samples and vertices

Paper `sg:concentration` has two finite families of independent variables.
Independent-set samples have sensitivity `2σ`, and allocation seeds have
sensitivity one. This file gives the exact finite-index form of `pre:azuma`
and its two-family specialization, preserving the full joint product law.
-/

namespace HadwigerConstant.Probability

open scoped BigOperators Classical

noncomputable section

universe u v w

/-- The application-specific finite-index form of paper `pre:azuma`, with
actual joint sampling and actual event probabilities. -/
theorem bounded_differences_pmf_fintype {ι : Type v} [Fintype ι] [DecidableEq ι]
    {A : ι → Type u} [∀ i, Fintype (A i)] (p : ∀ i, PMF (A i))
    (F : (∀ i, A i) → ℝ) (b : ι → ℝ) (hb : ∀ i, 0 ≤ b i)
    (hF : BoundedDifferences F b) (s : ℝ) (hs : 0 ≤ s) :
    ((productPMF p).toOuterMeasure {a | s ≤ |F a - expect (productPMF p) F|}).toReal ≤
      2 * Real.exp (-s ^ 2 / (2 * ∑ i, (b i) ^ 2)) := by
  letI : MeasurableSpace (∀ i, A i) := ⊤
  let c : NNReal := ⟨∑ i, (b i) ^ 2, Finset.sum_nonneg (fun i _ => sq_nonneg (b i))⟩
  have hmgf : ∀ t : ℝ,
      expect (productPMF p) (fun a => Real.exp (t * (F a - expect (productPMF p) F))) ≤
        Real.exp ((c : ℝ) * t ^ 2 / 2) :=
    fun t => expect_exp_centered_product_le_fintype p F b hb hF t
  have h := measure_abs_centered_le_of_mgf (productPMF p) F c hmgf s hs
  rw [MeasureTheory.measureReal_def] at h
  have hmeas : MeasurableSet {a | s ≤ |F a - expect (productPMF p) F|} := by trivial
  rw [PMF.toMeasure_apply_eq_toOuterMeasure_apply _ hmeas] at h
  exact h

/-- The two independent-variable families in paper `sg:concentration` have
the displayed exact sum of squared sensitivities. -/
theorem bounded_differences_pmf_two_families
    {ι : Type v} {J : Type w} [Fintype ι] [Fintype J] [DecidableEq ι] [DecidableEq J]
    {A : ι ⊕ J → Type u} [∀ i, Fintype (A i)] (p : ∀ i, PMF (A i))
    (F : (∀ i, A i) → ℝ) (b c : ℝ) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hF : BoundedDifferences F (Sum.elim (fun _ => b) (fun _ => c)))
    (s : ℝ) (hs : 0 ≤ s) :
    ((productPMF p).toOuterMeasure {a | s ≤ |F a - expect (productPMF p) F|}).toReal ≤
      2 * Real.exp (-s ^ 2 /
        (2 * ((Fintype.card ι : ℝ) * b ^ 2 + (Fintype.card J : ℝ) * c ^ 2))) := by
  have hnonnegative (i : ι ⊕ J) : 0 ≤ Sum.elim (fun _ => b) (fun _ => c) i := by
    cases i <;> assumption
  simpa only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul] using
    bounded_differences_pmf_fintype p F _ hnonnegative hF s hs

end

end HadwigerConstant.Probability
