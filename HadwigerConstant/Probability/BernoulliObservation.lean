import HadwigerConstant.Probability.BernoulliProduct
import HadwigerConstant.Probability.FiniteEvents
import HadwigerConstant.Probability.FiniteMapExpectations

/-! # The exact Bernoulli law of a finite event observation -/

namespace HadwigerConstant.Probability
open scoped BigOperators Classical
noncomputable section
universe u
variable {A : Type u} [Fintype A]

def eventBit (S : Set A) (a : A) : Bool := decide (a ∈ S)
def eventProbability (p : PMF A) (S : Set A) : ℝ := (p.toOuterMeasure S).toReal

omit [Fintype A] in
theorem eventProbability_nonneg (p : PMF A) (S : Set A) : 0 ≤ eventProbability p S :=
  ENNReal.toReal_nonneg

theorem eventProbability_le_one (p : PMF A) (S : Set A) : eventProbability p S ≤ 1 := by
  rw [eventProbability, ← expect_indicator]
  have h := expect_mono p (fun a => if a ∈ S then (1 : ℝ) else 0) (fun _ => 1)
    (by intro a; split_ifs <;> norm_num)
  simpa only [expect_const] using h

theorem eventBit_true_mass (p : PMF A) (S : Set A) :
    realMass (p.map (eventBit S)) true = eventProbability p S := by
  have h := expect_eq_value p (eventBit S) true
  have hfun : (fun a => @ite ℝ (eventBit S a = true) (Classical.propDecidable _) 1 0) =
      (fun a => if a ∈ S then 1 else 0) := by
    funext a
    by_cases ha : a ∈ S <;> simp [eventBit, ha]
  rw [hfun, expect_indicator] at h
  exact h.symm

/-- Mapping an actual event gives its whole Bernoulli PMF, not merely
the mean of its indicator. -/
theorem map_eventBit (p : PMF A) (S : Set A) :
    p.map (eventBit S) = bernoulliPMF (eventProbability p S)
      (eventProbability_nonneg p S) (eventProbability_le_one p S) := by
  apply PMF.ext
  intro b
  apply (ENNReal.toReal_eq_toReal_iff' ((p.map (eventBit S)).apply_ne_top b)
    ((bernoulliPMF _ _ _).apply_ne_top b)).mp
  change realMass (p.map (eventBit S)) b = realMass (bernoulliPMF _ _ _) b
  rw [realMass_bernoulliPMF]
  cases b
  · change realMass (p.map (eventBit S)) false = 1 - eventProbability p S
    have hsum := sum_realMass (p.map (eventBit S))
    have htrue := eventBit_true_mass p S
    simp only [Fintype.sum_bool] at hsum
    linarith
  · exact eventBit_true_mass p S

/-- A positive-probability fixed outcome lying in an event gives a
strictly positive event probability, as needed when dividing by pi_v. -/
theorem eventProbability_pos_of_mem (p : PMF A) (S : Set A) (a : A)
    (ha : p a ≠ 0) (haS : a ∈ S) : 0 < eventProbability p S := by
  have hmass : 0 < realMass p a := ENNReal.toReal_pos ha (p.apply_ne_top a)
  have hsum := Finset.single_le_sum
    (s := (Finset.univ : Finset A))
    (f := fun b => realMass p b * (if b ∈ S then (1 : ℝ) else 0))
    (fun b _ => mul_nonneg (realMass_nonneg p b) (by split_ifs <;> norm_num))
    (Finset.mem_univ a)
  have hmean : realMass p a ≤ expect p (fun b => if b ∈ S then (1 : ℝ) else 0) := by
    simpa only [expect, haS, if_true, mul_one] using hsum
  rw [expect_indicator] at hmean
  exact hmass.trans_le hmean

end
end HadwigerConstant.Probability
