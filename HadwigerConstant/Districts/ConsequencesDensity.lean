import HadwigerConstant.Districts.Mader
import HadwigerConstant.Districts.ConsequencesParameters
import HadwigerConstant.Graph.HighMinimumDegree

/-! # Exact density and order estimates used after Mader extraction -/

set_option autoImplicit false
namespace HadwigerConstant.Districts
open Graph
open Arithmetic.DistrictParameters
open scoped Classical

lemma psi_scale (mu k c : ℝ) (hc : 0 ≤ c) : Mader.psi (mu * c) (k * c) = Mader.psi mu k * c := by
  dsimp [Mader.psi, retainedDensity]
  have hrad : (mu * c) ^ 2 - 2 * (mu * c) * (k * c) = c ^ 2 * (mu ^ 2 - 2 * mu * k) := by ring
  rw [hrad, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq hc]
  ring

lemma district_psi_bound (t : ℕ) (ht : 0 < t) :
    (104 / 10 : ℝ) * t < Mader.psi ((577 / 50 : ℝ) * t) ((201 / 100 : ℝ) * t) := by
  rw [psi_scale _ _ _ (Nat.cast_nonneg _)]
  have h := mul_lt_mul_of_pos_right retained_density_bounds.1 (show (0 : ℝ) < t by exact_mod_cast ht)
  change (104 / 10 : ℝ) * t < retainedDensity (577 / 50) (201 / 100) * t
  have htR : (0 : ℝ) < t := by exact_mod_cast ht
  nlinarith

lemma junction_psi_bound (t : ℕ) (ht : 0 < t) :
    (5 : ℝ) * t < Mader.psi ((627 / 100 : ℝ) * t) ((2 : ℝ) * t) := by
  rw [psi_scale _ _ _ (Nat.cast_nonneg _)]
  have h := mul_lt_mul_of_pos_right retained_density_bounds.2 (show (0 : ℝ) < t by exact_mod_cast ht)
  change (5 : ℝ) * t < retainedDensity (627 / 100) 2 * t
  have htR : (0 : ℝ) < t := by exact_mod_cast ht
  nlinarith

lemma district_order_bound (t : ℕ) (hlarge : Real.exp 740 ≤ (t : ℝ)) :
    (10 : ℝ) ^ 16 * t * Real.log t < (t : ℝ) ^ (53 / 50 : ℝ) := by
  have hl := (large_t_domain hlarge).2
  have ht : (0 : ℝ) < t := by have h := (large_t_domain hlarge).1; exact_mod_cast (show 0 < t by omega)
  have h := district_order_rpow hl
  simpa only [Real.exp_log ht] using h

end HadwigerConstant.Districts
