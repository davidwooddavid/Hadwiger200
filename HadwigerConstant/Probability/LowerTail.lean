import HadwigerConstant.Probability.FiniteEvents

/-! # One-sided lower tails from the actual centred tail -/

namespace HadwigerConstant.Probability
open scoped Classical
noncomputable section
universe u

theorem lower_tail_le_centered_tail {A : Type u} [Fintype A]
    (p : PMF A) (F : A → ℝ) (a s : ℝ) (hmean : a ≤ expect p F) :
    (p.toOuterMeasure {x | F x ≤ a - s}).toReal ≤
      (p.toOuterMeasure {x | s ≤ |F x - expect p F|}).toReal := by
  rw [← expect_indicator, ← expect_indicator]
  apply expect_mono
  intro x
  simp only [Set.mem_setOf_eq]
  by_cases hx : F x ≤ a - s
  · have htail : s ≤ |F x - expect p F| := by
      have habs := neg_le_abs (F x - expect p F)
      linarith
    simp only [hx, htail, if_true]
    exact le_rfl
  · simp only [hx, if_false]
    positivity

end
end HadwigerConstant.Probability
