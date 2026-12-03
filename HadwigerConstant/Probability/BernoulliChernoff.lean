import HadwigerConstant.Probability.BernoulliProduct
import HadwigerConstant.Probability.ChernoffFinite

/-!
# Binomial Chernoff bounds for the actual reservation experiment

This combines the independently constructed colour-reservation product
law, its exact count mean and MGF, and the exact analytic tail bounds
of paper `pre:chernoff`. No tail probability is assumed.
-/

set_option autoImplicit false

namespace HadwigerConstant.Probability

universe u
variable {ι : Type u} [Fintype ι] [DecidableEq ι]
  [MeasurableSpace (ι → Bool)] [MeasurableSingletonClass (ι → Bool)]

/-- The lower binomial Chernoff tail for any specified list in the
independent colour reservation used by paper7.4. -/
theorem reservation_lower_tail (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (S : Finset ι) (hμ : 0 < p * S.card) (a : ℝ) (ha : 0 < a) :
    (reservationPMF (ι := ι) p hp0 hp1).toMeasure.real
      {ω | selectionCount S ω ≤ p * S.card - a} ≤
        Real.exp (-a ^ 2 / (2 * (p * S.card))) :=
  chernoff_lower_of_mgf _ _ _ hμ (expect_exp_selectionCount_le p hp0 hp1 S) a ha

/-- The upper binomial Chernoff tail for any specified list in the
same joint reservation experiment, with the exact factor a/3. -/
theorem reservation_upper_tail (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (S : Finset ι) (hμ : 0 < p * S.card) (a : ℝ) (ha : 0 < a) :
    (reservationPMF (ι := ι) p hp0 hp1).toMeasure.real
      {ω | p * S.card + a ≤ selectionCount S ω} ≤
        Real.exp (-a ^ 2 / (2 * (p * S.card + a / 3))) :=
  chernoff_upper_of_mgf _ _ _ hμ (expect_exp_selectionCount_le p hp0 hp1 S) a ha

/-- Both bounds of paper `pre:chernoff` for the actual binomial list
count, written in terms of its proved expectation. -/
theorem reservation_chernoff (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (S : Finset ι) (hμ : 0 < p * S.card) (a : ℝ) (ha : 0 < a) :
    let P := reservationPMF (ι := ι) p hp0 hp1
    let μ := expect P (selectionCount S)
    P.toMeasure.real {ω | selectionCount S ω ≤ μ - a} ≤ Real.exp (-a ^ 2 / (2 * μ)) ∧
      P.toMeasure.real {ω | μ + a ≤ selectionCount S ω} ≤
        Real.exp (-a ^ 2 / (2 * (μ + a / 3))) := by
  dsimp only
  rw [expect_selectionCount]
  exact ⟨reservation_lower_tail p hp0 hp1 S hμ a ha,
    reservation_upper_tail p hp0 hp1 S hμ a ha⟩

end HadwigerConstant.Probability
