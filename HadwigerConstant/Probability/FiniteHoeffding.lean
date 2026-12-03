import HadwigerConstant.Probability.Finite
import Mathlib.Probability.Moments.SubGaussian

/-!
# Hoeffding's lemma and two-sided tails for actual finite PMFs

Paper `pre:azuma`, used in `sg:concentration`, follows by exposing independent
coordinates and applying Hoeffding's lemma to successive centred averages.
This file connects finite real expectations to mathlib's checked sub-Gaussian
API. The oscillation bound below uses the manuscript's weaker variance proxy
`b²`, which gives exactly its denominator `2 sum b_i²`.
-/

namespace HadwigerConstant.Probability

open MeasureTheory ProbabilityTheory
open scoped BigOperators Classical

noncomputable section

universe u

variable {α : Type u} [Fintype α]

/-- A finite MGF inequality supplies an actual sub-Gaussian PMF law for
the concentration estimates in paper `pre:azuma`. -/
theorem hasSubgaussianMGF_of_expect_exp_le [MeasurableSpace α] [MeasurableSingletonClass α]
    (p : PMF α) (F : α → ℝ) (c : NNReal)
    (h : ∀ t : ℝ, expect p (fun a => Real.exp (t * F a)) ≤ Real.exp ((c : ℝ) * t ^ 2 / 2)) :
    HasSubgaussianMGF F c p.toMeasure where
  integrable_exp_mul _ := Integrable.of_finite
  mgf_le t := by
    rw [mgf, ← expect_eq_integral]
    exact h t

/-- The one-coordinate centred MGF estimate used in paper `pre:azuma`, obtained
from mathlib's Hoeffding lemma with the same variance proxy as the manuscript. -/
theorem expect_exp_centered_le_of_oscillation (p : PMF α) (F : α → ℝ) (b : ℝ)
    (hb : 0 ≤ b) (hF : ∀ a a', |F a - F a'| ≤ b) (t : ℝ) :
    expect p (fun a => Real.exp (t * (F a - expect p F))) ≤ Real.exp (b ^ 2 * t ^ 2 / 2) := by
  letI : MeasurableSpace α := ⊤
  obtain ⟨a₀, _⟩ := p.support_nonempty
  have hbounded : ∀ᵐ a ∂p.toMeasure, F a ∈ Set.Icc (F a₀ - b) (F a₀ + b) := by
    apply ae_of_all
    intro a
    have h := abs_le.mp (hF a a₀)
    constructor <;> linarith
  have hsub := hasSubgaussianMGF_of_mem_Icc
    (measurable_of_finite F).aemeasurable hbounded
  have h := hsub.mgf_le t
  rw [mgf, ← expect_eq_integral p F, ← expect_eq_integral] at h
  have hparameter :
      (((‖(F a₀ + b) - (F a₀ - b)‖₊ / 2) ^ 2 : NNReal) : ℝ) = b ^ 2 := by
    have hdiff : (F a₀ + b) - (F a₀ - b) = 2 * b := by ring
    simp [hdiff, Real.norm_eq_abs, abs_of_nonneg hb]
  simpa only [hparameter] using h

/-- The two-sided sub-Gaussian tail estimate used in `pre:azuma`, stated for an
actual finite PMF and its actual expectation. -/
theorem measure_abs_centered_le_of_mgf [MeasurableSpace α] [MeasurableSingletonClass α]
    (p : PMF α) (F : α → ℝ) (c : NNReal)
    (hmgf : ∀ t : ℝ, expect p (fun a => Real.exp (t * (F a - expect p F))) ≤
      Real.exp ((c : ℝ) * t ^ 2 / 2))
    (u : ℝ) (hu : 0 ≤ u) :
    p.toMeasure.real {a | u ≤ |F a - expect p F|} ≤
      2 * Real.exp (-u ^ 2 / (2 * (c : ℝ))) := by
  have hsub := hasSubgaussianMGF_of_expect_exp_le p (fun a => F a - expect p F) c hmgf
  have hright := hsub.measure_ge_le hu
  have hleft := hsub.neg.measure_ge_le hu
  have hevent : {a | u ≤ |F a - expect p F|} =
      {a | u ≤ F a - expect p F} ∪ {a | u ≤ -(F a - expect p F)} := by
    ext a
    simp only [Set.mem_setOf_eq, Set.mem_union]
    exact le_abs
  rw [hevent]
  have hunion := measureReal_union_le (μ := p.toMeasure)
    {a | u ≤ F a - expect p F} {a | u ≤ -(F a - expect p F)}
  have hleft' : p.toMeasure.real {a | u ≤ -(F a - expect p F)} ≤
      Real.exp (-u ^ 2 / (2 * (c : ℝ))) := hleft
  linarith

end

end HadwigerConstant.Probability
