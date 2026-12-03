import HadwigerConstant.Probability.Finite

/-!
# Exact finite event and coordinate laws

Paper `sg:concentration` requires the full sampling law and the uniform
conditional allocation law. These adapters express actual event probabilities
as finite indicator expectations and identify the exact PMF of each independent
product coordinate.
-/

namespace HadwigerConstant.Probability

open MeasureTheory
open scoped BigOperators Classical

noncomputable section

universe u v

variable {α : Type u} {β : Type v}

/-- Indicator expectation is the actual event probability for the finite
sampling laws of paper `sg:concentration`. -/
theorem expect_indicator [Fintype α] (p : PMF α) (S : Set α) :
    expect p (fun a => if a ∈ S then 1 else 0) = (p.toOuterMeasure S).toReal := by
  rw [PMF.toOuterMeasure_apply_fintype, ENNReal.toReal_sum]
  · apply Finset.sum_congr rfl
    intro a _
    by_cases ha : a ∈ S <;> simp [realMass, ha]
  · intro a _
    by_cases ha : a ∈ S
    · simpa [ha] using p.apply_ne_top a
    · simp [ha]

/-- An indicator of one value computes the exact pushed-forward point mass
used to certify the conditional allocation law in `sg:concentration`. -/
theorem expect_eq_value [Fintype α] (p : PMF α) (f : α → β) (b : β) :
    expect p (fun a => if f a = b then 1 else 0) = ((p.map f) b).toReal := by
  have h := expect_indicator p (f ⁻¹' {b})
  rw [← PMF.toOuterMeasure_map_apply, PMF.toOuterMeasure_apply_singleton] at h
  exact h

/-- Each coordinate of the joint independent law in `sg:concentration` has
exactly its specified PMF, not only its specified mean. -/
theorem productPMF_map_eval {ι : Type v} [Fintype ι] [DecidableEq ι]
    {A : ι → Type u} [∀ i, Fintype (A i)] (p : ∀ i, PMF (A i)) (j : ι) :
    (productPMF p).map (Function.eval j) = p j := by
  letI : ∀ i, MeasurableSpace (A i) := fun _ => ⊤
  apply PMF.toMeasure_injective
  rw [← PMF.toMeasure_map (Function.eval j) (productPMF p) (measurable_pi_apply j), productPMF_toMeasure,
    Measure.pi_map_eval]
  simp

end

end HadwigerConstant.Probability
