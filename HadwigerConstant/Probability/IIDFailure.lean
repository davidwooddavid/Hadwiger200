import HadwigerConstant.Probability.BernoulliObservation
import HadwigerConstant.Probability.BernoulliShares

/-! # Exact independent failure probability for any finite event -/

namespace HadwigerConstant.Probability
open scoped Classical
noncomputable section
universe u v
variable {A : Type u} [Fintype A] {I : Type v} [Fintype I] [DecidableEq I]

theorem iid_avoid_probability (p : PMF A) (S : Set A) :
    ((productPMF (fun _ : I => p)).toOuterMeasure {x | ∀ i, x i ∉ S}).toReal =
      (1 - eventProbability p S) ^ Fintype.card I := by
  let bits := fun x : I → A => fun i => eventBit S (x i)
  have hmap : (productPMF (fun _ : I => p)).map bits =
      reservationPMF (ι := I) (eventProbability p S)
        (eventProbability_nonneg p S) (eventProbability_le_one p S) := by
    rw [productPMF_map_coordinates]
    simp only [map_eventBit, reservationPMF]
  have hbit (x : I → A) : successCount (bits x) = 0 ↔ ∀ i, x i ∉ S := by
    simp [successCount, bits, eventBit, Finset.filter_eq_empty_iff]
  calc
    _ = expect (productPMF (fun _ : I => p))
        (fun x => if successCount (bits x) = 0 then (1 : ℝ) else 0) := by
      rw [← expect_indicator]
      congr 1
      funext x
      simp only [Set.mem_setOf_eq, ← hbit]
    _ = expect ((productPMF (fun _ : I => p)).map bits)
        (fun b => if successCount b = 0 then (1 : ℝ) else 0) := by
      convert (expect_map (productPMF (fun _ : I => p)) bits
        (fun b => if successCount b = 0 then (1 : ℝ) else 0)).symm using 1
    _ = _ := by rw [hmap, expect_no_success]

/-- The exponential upper bound used when choosing the small dominating
set in sg:cut-tests. -/
theorem iid_avoid_probability_le_exp (p : PMF A) (S : Set A) :
    ((productPMF (fun _ : I => p)).toOuterMeasure {x | ∀ i, x i ∉ S}).toReal ≤
      Real.exp (-(eventProbability p S * Fintype.card I)) := by
  rw [iid_avoid_probability]
  have hp : 0 ≤ 1 - eventProbability p S := by linarith [eventProbability_le_one p S]
  calc
    _ ≤ Real.exp (-eventProbability p S) ^ Fintype.card I := by
      apply pow_le_pow_left₀ hp
      linarith [Real.add_one_le_exp (-eventProbability p S)]
    _ = _ := by
      rw [← Real.exp_nat_mul]
      congr 1
      ring

end
end HadwigerConstant.Probability
