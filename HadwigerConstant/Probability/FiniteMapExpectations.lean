import HadwigerConstant.Probability.FiniteEvents

/-!
# Expectations under actual finite observations

Paper `sg:concentration` centres allocation deviations at a conditional
expectation. Observing a finite random experiment preserves the expectation of
every function of the observation. The finite sums below include all preimages,
so non-injective observations such as the surviving-set map are allowed.
-/

namespace HadwigerConstant.Probability

open scoped BigOperators Classical

noncomputable section

universe u v

variable {α : Type u} {β : Type v} [Fintype α] [Fintype β]

omit [Fintype β] in
/-- The real mass of a finite observation adds every preimage mass in
paper `sg:concentration`. -/
theorem realMass_map (p : PMF α) (f : α → β) (b : β) :
    realMass (p.map f) b = ∑ a : α, if b = f a then realMass p a else 0 := by
  rw [realMass, PMF.map_apply, tsum_fintype, ENNReal.toReal_sum]
  · apply Finset.sum_congr rfl
    intro a _
    by_cases h : b = f a <;> simp [h, realMass]
  · intro a _
    by_cases h : b = f a
    · simpa [h] using p.apply_ne_top a
    · simp [h]

/-- Observing the experiment preserves the exact expectation of any function
of that observation in paper `sg:concentration`. -/
theorem expect_map (p : PMF α) (f : α → β) (F : β → ℝ) :
    expect (p.map f) F = expect p (fun a => F (f a)) := by
  simp only [expect, realMass_map, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  simp

end

end HadwigerConstant.Probability
