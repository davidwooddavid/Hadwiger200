import HadwigerConstant.Probability.FiniteEvents

/-! # Exact complementary-event probabilities for finite laws -/

namespace HadwigerConstant.Probability
open scoped Classical
noncomputable section
universe u

theorem event_complement_probability {A : Type u} [Fintype A] (p : PMF A) (S : Set A) :
    (p.toOuterMeasure Sᶜ).toReal = 1 - (p.toOuterMeasure S).toReal := by
  calc
    (p.toOuterMeasure Sᶜ).toReal =
        expect p (fun a => if a ∈ Sᶜ then (1 : ℝ) else 0) :=
      by convert (expect_indicator p Sᶜ).symm using 1; congr!
    _ = expect p (fun a => 1 - (if a ∈ S then (1 : ℝ) else 0)) := by
      congr 1
      funext a
      by_cases ha : a ∈ S <;> simp [ha]
    _ = 1 - (p.toOuterMeasure S).toReal := by
      rw [expect_sub, expect_const, expect_indicator]

end
end HadwigerConstant.Probability
