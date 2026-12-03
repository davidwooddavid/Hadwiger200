import HadwigerConstant.Probability.BoundedDifferences

/-!
# The finite sampling form of the paper's Azuma bound

Paper `sg:concentration` applies `pre:azuma` to finitely many finite-valued
independent samples and allocation seeds. The statements below concern the
actual product PMF, its actual expectation and its actual event probability.
They retain the manuscript's denominator `2 sum b_i²`.
-/

namespace HadwigerConstant.Probability

open scoped BigOperators Classical

noncomputable section

universe u

/-- Paper `pre:azuma` for the actual finite independent product laws used by
`sg:concentration`, with exactly the manuscript's two-sided tail bound. -/
theorem bounded_differences_pmf {n : ℕ} {A : Fin n → Type u} [∀ i, Fintype (A i)]
    (p : ∀ i, PMF (A i)) (F : (∀ i, A i) → ℝ) (b : Fin n → ℝ)
    (hb : ∀ i, 0 ≤ b i) (hF : BoundedDifferences F b) (u : ℝ) (hu : 0 ≤ u) :
    ((productPMF p).toOuterMeasure {a | u ≤ |F a - expect (productPMF p) F|}).toReal ≤
      2 * Real.exp (-u ^ 2 / (2 * ∑ i, (b i) ^ 2)) := by
  letI : MeasurableSpace (∀ i, A i) := ⊤
  let c : NNReal := ⟨∑ i, (b i) ^ 2, Finset.sum_nonneg (fun i _ => sq_nonneg (b i))⟩
  have hmgf : ∀ t : ℝ,
      expect (productPMF p) (fun a => Real.exp (t * (F a - expect (productPMF p) F))) ≤
        Real.exp ((c : ℝ) * t ^ 2 / 2) :=
    fun t => expect_exp_centered_product_le p F b hb hF t
  have h := measure_abs_centered_le_of_mgf (productPMF p) F c hmgf u hu
  rw [MeasureTheory.measureReal_def] at h
  have hmeas : MeasurableSet {a | u ≤ |F a - expect (productPMF p) F|} := by trivial
  rw [PMF.toMeasure_apply_eq_toOuterMeasure_apply _ hmeas] at h
  exact h

/-- The uniform-sensitivity consequence stated in paper `pre:azuma`, for the
finite sampling laws used in `sg:concentration`. -/
theorem bounded_differences_pmf_uniform {n : ℕ} {A : Fin n → Type u} [∀ i, Fintype (A i)]
    (p : ∀ i, PMF (A i)) (F : (∀ i, A i) → ℝ) (b : ℝ)
    (hb : 0 ≤ b) (hF : BoundedDifferences F (fun _ => b)) (u : ℝ) (hu : 0 ≤ u) :
    ((productPMF p).toOuterMeasure {a | u ≤ |F a - expect (productPMF p) F|}).toReal ≤
      2 * Real.exp (-u ^ 2 / (2 * (n : ℝ) * b ^ 2)) := by
  simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_assoc] using
    bounded_differences_pmf p F (fun _ => b) (fun _ => hb) hF u hu

end

end HadwigerConstant.Probability
