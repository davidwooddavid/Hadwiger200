import HadwigerConstant.Probability.Finite
import HadwigerConstant.Probability.ChernoffAnalytic

/-!
# Exact Chernoff tails from the binomial moment bound

These actual finite-measure inequalities implement paper
`pre:chernoff`. The hypothesis is the Poisson upper bound on the full
moment generating function. The independent Bernoulli product file
proves that hypothesis for the reservation experiment itself.
-/

set_option autoImplicit false

namespace HadwigerConstant.Probability

open MeasureTheory ProbabilityTheory

universe u
variable {Ω : Type u} [Fintype Ω] [MeasurableSpace Ω] [MeasurableSingletonClass Ω]

/-- The lower-tail half of paper `pre:chernoff`, from the exact binomial
moment bound. The threshold and probability refer to the actual finite PMF. -/
theorem chernoff_lower_of_mgf (P : PMF Ω) (X : Ω → ℝ) (μ : ℝ) (hμ : 0 < μ)
    (hmgf : ∀ t : ℝ, expect P (fun ω => Real.exp (t * X ω)) ≤
      Real.exp (μ * (Real.exp t - 1))) (a : ℝ) (ha : 0 < a) :
    P.toMeasure.real {ω | X ω ≤ μ - a} ≤ Real.exp (-a ^ 2 / (2 * μ)) := by
  let t := -a / μ
  have ht : t ≤ 0 := by dsimp [t]; exact div_nonpos_of_nonpos_of_nonneg (by linarith) hμ.le
  have hMarkov := measure_le_le_exp_mul_mgf (μ := P.toMeasure) (X := X) (t := t)
    (μ - a) ht (Integrable.of_finite (μ := P.toMeasure))
  rw [mgf, ← expect_eq_integral] at hMarkov
  have hmoment := mul_le_mul_of_nonneg_left (hmgf t) (Real.exp_pos (-t * (μ - a))).le
  have hrem := exp_sub_one_sub_le_half_sq ht
  have hremμ := mul_le_mul_of_nonneg_left hrem hμ.le
  have hidentity : -t * (μ - a) + μ * (t + t ^ 2 / 2) = -a ^ 2 / (2 * μ) := by
    dsimp [t]
    field_simp
    ring
  calc
    _ ≤ Real.exp (-t * (μ - a)) * Real.exp (μ * (Real.exp t - 1)) :=
      hMarkov.trans hmoment
    _ = Real.exp (-t * (μ - a) + μ * (Real.exp t - 1)) := (Real.exp_add _ _).symm
    _ ≤ Real.exp (-t * (μ - a) + μ * (t + t ^ 2 / 2)) := by
      apply Real.exp_le_exp.mpr
      linarith
    _ = _ := congrArg Real.exp hidentity

/-- The upper-tail half of paper `pre:chernoff`, with the exact
Bernstein denominator `2*(mu+a/3)`. -/
theorem chernoff_upper_of_mgf (P : PMF Ω) (X : Ω → ℝ) (μ : ℝ) (hμ : 0 < μ)
    (hmgf : ∀ t : ℝ, expect P (fun ω => Real.exp (t * X ω)) ≤
      Real.exp (μ * (Real.exp t - 1))) (a : ℝ) (ha : 0 < a) :
    P.toMeasure.real {ω | μ + a ≤ X ω} ≤ Real.exp (-a ^ 2 / (2 * (μ + a / 3))) := by
  let t := a / (μ + a / 3)
  have hden : 0 < μ + a / 3 := by linarith
  have ht : 0 ≤ t := div_nonneg ha.le hden.le
  have ht3 : t < 3 := by
    dsimp [t]
    apply (div_lt_iff₀ hden).mpr
    linarith
  have hMarkov := measure_ge_le_exp_mul_mgf (μ := P.toMeasure) (X := X) (t := t)
    (μ + a) ht (Integrable.of_finite (μ := P.toMeasure))
  rw [mgf, ← expect_eq_integral] at hMarkov
  have hmoment := mul_le_mul_of_nonneg_left (hmgf t) (Real.exp_pos (-t * (μ + a))).le
  have hrem := exp_sub_one_sub_le_bernstein ht ht3
  have hremμ := mul_le_mul_of_nonneg_left hrem hμ.le
  have hsmallDen : 0 < 1 - t / 3 := by linarith
  have hidentity : -t * (μ + a) + μ * (t + t ^ 2 / (2 * (1 - t / 3))) =
      -a ^ 2 / (2 * (μ + a / 3)) := by
    have hn : 1 - (a / (μ + a / 3)) / 3 ≠ 0 := hsmallDen.ne'
    dsimp [t]
    field_simp [hμ.ne', hden.ne', hn]
    ring
  calc
    _ ≤ Real.exp (-t * (μ + a)) * Real.exp (μ * (Real.exp t - 1)) :=
      hMarkov.trans hmoment
    _ = Real.exp (-t * (μ + a) + μ * (Real.exp t - 1)) := (Real.exp_add _ _).symm
    _ ≤ Real.exp (-t * (μ + a) + μ * (t + t ^ 2 / (2 * (1 - t / 3)))) := by
      apply Real.exp_le_exp.mpr
      linarith
    _ = _ := congrArg Real.exp hidentity

end HadwigerConstant.Probability
