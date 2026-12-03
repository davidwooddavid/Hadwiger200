import HadwigerConstant.Probability.BinOccupancy
import HadwigerConstant.Probability.EventMonotonicity

/-! # Lower-tail concentration for occupied colour bins -/

namespace HadwigerConstant.Probability
open scoped BigOperators Classical
noncomputable section
universe u v
variable {C : Type u} {B : Type v} [Fintype C] [Fintype B]
variable [DecidableEq C] [DecidableEq B]

/-- The exact empty-bin probability has the exponential upper bound used in
the paper, without independence assumptions between distinct bins. -/
theorem binAssignment_avoid_le_exp (hB : 0 < Fintype.card B) (L : Finset C) (b : B) :
    ((binAssignmentLaw (C := C) hB).toOuterMeasure {f | b ∉ L.image f}).toReal ≤
      Real.exp (-(L.card : ℝ) / Fintype.card B) := by
  rw [binAssignment_avoid_probability]
  have hB1 : (1 : ℝ) ≤ Fintype.card B := by exact_mod_cast hB
  have hp0 : 0 ≤ 1 - 1 / (Fintype.card B : ℝ) := by
    have h := (div_le_one (by positivity : (0 : ℝ) < Fintype.card B)).mpr hB1
    linarith
  calc
    _ ≤ (Real.exp (-(1 / (Fintype.card B : ℝ)))) ^ L.card := by
      apply pow_le_pow_left₀ hp0
      linarith [Real.add_one_le_exp (-(1 / (Fintype.card B : ℝ)))]
    _ = _ := by rw [← Real.exp_nat_mul]; congr 1; ring

/-- The lower-tail estimate for a list and a batch, with precisely one unit
of sensitivity for each colour of the list and zero for every other colour. -/
theorem occupiedBinCount_lower_tail (hB : 0 < Fintype.card B)
    (L : Finset C) (batch : Finset B) (φ γ : ℝ) (hγ : 0 ≤ γ)
    (hmean : (1 / φ + γ) * batch.card ≤
      expect (binAssignmentLaw (C := C) hB) (occupiedBinCount L batch)) :
    ((binAssignmentLaw (C := C) hB).toOuterMeasure
      {f | occupiedBinCount L batch f < (batch.card : ℝ) / φ}).toReal ≤
      2 * Real.exp (-(γ * batch.card)^2 / (2 * (L.card : ℝ))) := by
  have htail := bounded_differences_pmf_fintype (fun _ : C => finiteUniform B hB)
    (occupiedBinCount L batch) (fun c => if c ∈ L then 1 else 0)
    (fun c => by split_ifs <;> norm_num) (occupiedBinCount_boundedDifferences L batch)
    (γ * batch.card) (by positivity)
  have hsum : (∑ c : C, (if c ∈ L then (1 : ℝ) else 0)^2) = L.card := by
    simp only [ite_pow, one_pow, zero_pow (by norm_num : (2 : ℕ) ≠ 0)]
    simp
  rw [hsum] at htail
  apply le_trans (event_probability_mono (binAssignmentLaw (C := C) hB) ?_) htail
  intro f hf
  have hbelow : occupiedBinCount L batch f < (batch.card : ℝ) / φ := hf
  have habs := neg_le_abs (occupiedBinCount L batch f -
    expect (binAssignmentLaw (C := C) hB) (occupiedBinCount L batch))
  change γ * (batch.card : ℝ) ≤ |occupiedBinCount L batch f -
    expect (binAssignmentLaw (C := C) hB) (occupiedBinCount L batch)|
  rw [div_eq_mul_inv] at hbelow
  rw [one_div] at hmean
  nlinarith

end
end HadwigerConstant.Probability
