import HadwigerConstant.SmallGraphs.AllocationConditioning

/-!
# One sensitivity budget for all small-graph observables

Paper `sg:concentration` treats any number of independent copies bounded by
its stage parameter `q`. The actual sample count remains `q'` below. Only the
upper bound on its sum of squared sensitivities uses `q`.
-/

namespace HadwigerConstant.SmallGraphs

open Graph Probability
open scoped BigOperators Classical

noncomputable section

universe u

variable {V : Type u} [Fintype V] [DecidableEq V]

omit [DecidableEq V] in
/-- The elementary order estimate used in paper `sg:concentration`. -/
theorem vertex_order_budget (q N σ : ℕ) (n r : ℝ)
    (hcard : (Fintype.card V : ℝ) ≤ n) (hn : n ≤ r * σ)
    (_hr : 0 ≤ r) (hrN : r ≤ N) (hσ : 1 ≤ σ) (hq : 1 ≤ q) :
    (Fintype.card V : ℝ) ≤ (q : ℝ) * N * (σ : ℝ) ^ 2 := by
  have hσR : (1 : ℝ) ≤ σ := by exact_mod_cast hσ
  have hqR : (1 : ℝ) ≤ q := by exact_mod_cast hq
  calc
    (Fintype.card V : ℝ) ≤ n := hcard
    _ ≤ r * σ := hn
    _ ≤ r * (σ : ℝ) ^ 2 := by nlinarith
    _ ≤ (N : ℝ) * (σ : ℝ) ^ 2 := mul_le_mul_of_nonneg_right hrN (sq_nonneg _)
    _ ≤ (q : ℝ) * N * (σ : ℝ) ^ 2 := by
      nlinarith [mul_nonneg (Nat.cast_nonneg N) (sq_nonneg (σ : ℝ))]

/-- The common squared-sensitivity budget for at most `q` copies in
paper `sg:concentration`. -/
theorem basic_sample_budget_le (q' q N σ : ℕ) (hcopies : q' ≤ q) :
    (∑ _ : Fin q' × Fin N, (2 * (σ : ℝ)) ^ 2) ≤
      5 * (q : ℝ) * N * (σ : ℝ) ^ 2 := by
  have hq : (q' : ℝ) ≤ q := by exact_mod_cast hcopies
  have hraw := sample_squared_budget q' N σ
  have hprod : (q' : ℝ) * N * (σ : ℝ) ^ 2 ≤ (q : ℝ) * N * (σ : ℝ) ^ 2 := by
    gcongr
  have hnonneg : 0 ≤ (q : ℝ) * N * (σ : ℝ) ^ 2 := by positivity
  linarith

/-- Cardinality concentration for the actual law of any number of copies
at most `q`, using the paper's common denominator. -/
theorem size_concentration_common {p : PMF (Finset V)} {q' q N : ℕ}
    (hcopies : q' ≤ q) (X : Samples p q' N → Finset V) (σ : ℕ)
    (hX : BoundedSampleChanges X σ) (s : ℝ) (hs : 0 ≤ s) :
    ((sampleLaw p q' N).toOuterMeasure
      {a | s ≤ |((X a).card : ℝ) - expect (sampleLaw p q' N) (fun a => ((X a).card : ℝ))|}).toReal ≤
      2 * Real.exp (-s ^ 2 / (10 * (q : ℝ) * N * (σ : ℝ) ^ 2)) := by
  have h := bounded_differences_pmf_of_budget (fun _ : Fin q' × Fin N => onSupport p)
    (fun a => ((X a).card : ℝ)) (fun _ => 2 * (σ : ℝ)) (fun _ => by positivity)
    (size_boundedDifferences X σ hX) (5 * (q : ℝ) * N * (σ : ℝ) ^ 2)
    (by positivity) (basic_sample_budget_le q' q N σ hcopies) s hs
  have hden : 2 * (5 * (q : ℝ) * N * (σ : ℝ) ^ 2) =
      10 * (q : ℝ) * N * (σ : ℝ) ^ 2 := by ring
  simpa only [sampleLaw, hden] using h

/-- Fractional chromatic concentration for the actual law of any number of
copies at most `q`, using the paper's common denominator. -/
theorem fractional_concentration_common (G : SimpleGraph V) {p : PMF (Finset V)} {q' q N : ℕ}
    (hcopies : q' ≤ q) (X : Samples p q' N → Finset V) (σ : ℕ)
    (hX : BoundedSampleChanges X σ) (s : ℝ) (hs : 0 ≤ s) :
    ((sampleLaw p q' N).toOuterMeasure
      {a | s ≤ |fractionalChromaticNumber (G.induce ((X a : Finset V) : Set V)) -
        expect (sampleLaw p q' N) (fun a => fractionalChromaticNumber
          (G.induce ((X a : Finset V) : Set V)))|}).toReal ≤
      2 * Real.exp (-s ^ 2 / (10 * (q : ℝ) * N * (σ : ℝ) ^ 2)) := by
  have h := bounded_differences_pmf_of_budget (fun _ : Fin q' × Fin N => onSupport p)
    (fun a => fractionalChromaticNumber (G.induce ((X a : Finset V) : Set V)))
    (fun _ => 2 * (σ : ℝ)) (fun _ => by positivity)
    (fractional_boundedDifferences G X σ hX) (5 * (q : ℝ) * N * (σ : ℝ) ^ 2)
    (by positivity) (basic_sample_budget_le q' q N σ hcopies) s hs
  have hden : 2 * (5 * (q : ℝ) * N * (σ : ℝ) ^ 2) =
      10 * (q : ℝ) * N * (σ : ℝ) ^ 2 := by ring
  simpa only [sampleLaw, hden] using h

end

end HadwigerConstant.SmallGraphs
