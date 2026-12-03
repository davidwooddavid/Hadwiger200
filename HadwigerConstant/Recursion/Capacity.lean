import HadwigerConstant.Recursion.Parameters

/-! # Passing the full additive reserve separately to every recursive leaf -/

set_option autoImplicit false
namespace HadwigerConstant.Recursion
open Arithmetic.Assembly Arithmetic.EntryMargins

lemma recursive_child_threshold (listCase : Bool) (i : Fin 7) {a child t : ℕ} {θ : ℝ}
    (ha : (10 : ℝ)^10 ≤ a) (hθ : θ ≤ 2) (hScale : θ*a = t)
    (hRound : |(child : ℝ)-recursiveLoad listCase i*a| ≤ 3) :
    psi listCase child t ≤
      (recursiveCoefficient listCase-initialHostLoss listCase-cost listCase θ (recursiveWord i))*a+
        10000*(paperReserveThreshold : ℝ) := by
  have hC := (recursive_coefficient_pos listCase).le
  have haNonneg : (0 : ℝ) ≤ a := Nat.cast_nonneg _
  have hCap := recursive_capacity_identity listCase i
  change recursiveCoefficient listCase-(initialHostLoss listCase+2*historyCoefficient+
    cost listCase 2 (recursiveWord i))-recursiveCoefficient listCase*recursiveLoad listCase i = _ at hCap
  have hHistory : historyCoefficient*θ ≤ 2*historyCoefficient := by
    norm_num [historyCoefficient] at ⊢
    linarith
  have hMonotone := leaf_cost_mono listCase i hθ (le_refl (2 : ℝ))
  have hCharges : historyCoefficient*θ+cost listCase θ (recursiveWord i) ≤
      2*historyCoefficient+cost listCase 2 (recursiveWord i) := add_le_add hHistory hMonotone
  have hChild : (child : ℝ) ≤ recursiveLoad listCase i*a+3 := by
    have h := (abs_le.mp hRound).2
    linarith
  have hAvailable := recursive_capacity_after_rounding hC haNonneg hCap hCharges hChild
    (recursive_rounding_margin listCase ha)
  have hMin : ((min child paperReserveThreshold : ℕ) : ℝ) ≤ paperReserveThreshold := by
    exact_mod_cast Nat.min_le_right child paperReserveThreshold
  dsimp [psi]
  rw [← hScale]
  nlinarith

assert_no_sorry recursive_child_threshold
#print axioms recursive_child_threshold
end HadwigerConstant.Recursion
