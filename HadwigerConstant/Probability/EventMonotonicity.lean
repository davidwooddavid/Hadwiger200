import HadwigerConstant.Probability.FiniteEvents

/-! # Monotonicity of actual finite real event probabilities -/

namespace HadwigerConstant.Probability
open scoped Classical
noncomputable section
universe u

theorem event_probability_mono {A : Type u} [Fintype A] (p : PMF A)
    {S T : Set A} (hST : S ⊆ T) :
    (p.toOuterMeasure S).toReal ≤ (p.toOuterMeasure T).toReal := by
  rw [← expect_indicator, ← expect_indicator]
  apply expect_mono
  intro a
  by_cases ha : a ∈ S
  · rw [if_pos ha, if_pos (hST ha)]
  · rw [if_neg ha]
    split_ifs <;> norm_num

end
end HadwigerConstant.Probability
