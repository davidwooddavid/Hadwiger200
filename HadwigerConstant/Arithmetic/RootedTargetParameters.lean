import HadwigerConstant.Districts.ConsequencesParameters

/-!
# The exact small clique and sampling parameters in Lemma8.8

The small clique order is defined by the paper's actual ceiling.
Taylor's inequality controls the rounding uniformly for log t>=740.
The later gamma and p0 estimates use the same small clique order.
-/

set_option autoImplicit false
namespace HadwigerConstant.Arithmetic.RootedTargetParameters
open scoped Classical

/-- The exact small clique order in8.8 and8.9. -/
noncomputable def smallCliqueSize (t : ℕ) : ℕ :=
  2 * ⌈(t : ℝ) / (100 * (Real.log t) ^ 2)⌉₊

/-- The exact small-set density threshold in8.8. -/
noncomputable def targetGamma (t : ℕ) : ℝ :=
  30 * (smallCliqueSize t : ℝ) * Real.sqrt (Real.log (smallCliqueSize t))

/-- The exact size of the uniformly selected clique-minor host in8.8. -/
noncomputable def targetP0 (t : ℕ) : ℕ := ⌈100 * targetGamma t⌉₊ + 1

/-- A fifth Taylor term uniformly dominates the rounding error scale. -/
theorem sixty_thousand_sq_le_exp {u : ℝ} (hu : 740 ≤ u) :
    60000 * u ^ 2 ≤ Real.exp u := by
  have he := Real.pow_div_factorial_le_exp u (show 0 ≤ u by linarith) 5
  norm_num [Nat.factorial] at he
  have hu3 : (740 : ℝ) ^ 3 ≤ u ^ 3 := pow_le_pow_left₀ (by norm_num) hu 3
  have hmul := mul_le_mul_of_nonneg_right hu3 (sq_nonneg u)
  have hle : 60000 * u ^ 2 ≤ u ^ 5 / 120 := by nlinarith [sq_nonneg u]
  exact hle.trans he

/-- Both bounds on the actual small clique order, throughout the full
integer-t domain. The source's weaker lower bound4 is retained. -/
theorem small_clique_bounds (t : ℕ) (hlarge : Real.exp 740 ≤ (t : ℝ)) :
    4 ≤ smallCliqueSize t ∧ (smallCliqueSize t : ℝ) < (4 / (10 : ℝ) ^ 8) * t := by
  have htpos : 0 < (t : ℝ) := (Real.exp_pos _).trans_le hlarge
  have hlog := (Districts.large_t_domain hlarge).2
  let u := Real.log (t : ℝ)
  have hu : 740 ≤ u := hlog
  have hu0 : 0 < u := by linarith
  have hden : 0 < 100 * u ^ 2 := by positivity
  let base := (t : ℝ) / (100 * u ^ 2)
  have hbase : base * (100 * u ^ 2) = (t : ℝ) := div_mul_cancel₀ _ hden.ne'
  have h60000 : 60000 * u ^ 2 ≤ (t : ℝ) := by
    simpa only [u, Real.exp_log htpos] using sixty_thousand_sq_le_exp hu
  have hbase600 : 600 ≤ base := by
    dsimp [base]
    apply (le_div_iff₀ hden).mpr
    nlinarith only [h60000]
  have hcLower : base ≤ (⌈base⌉₊ : ℝ) := Nat.le_ceil base
  have hcUpper : (⌈base⌉₊ : ℝ) < base + 1 := Nat.ceil_lt_add_one (by dsimp [base]; positivity)
  have hsCast : (smallCliqueSize t : ℝ) = 2 * (⌈base⌉₊ : ℝ) := by
    simp only [smallCliqueSize, Nat.cast_mul, Nat.cast_ofNat]
    rfl
  have hlow : 4 ≤ smallCliqueSize t := by
    exact_mod_cast (show (4 : ℝ) ≤ smallCliqueSize t by linarith)
  have hu2 : (740 : ℝ) ^ 2 ≤ u ^ 2 := by nlinarith
  have hnum : (2 : ℝ) ≤ (37 / (10 : ℝ) ^ 9) * (100 * u ^ 2) := by nlinarith only [hu2]
  have hnumT := mul_le_mul_of_nonneg_right hnum htpos.le
  have h2base : 2 * base ≤ (37 / (10 : ℝ) ^ 9) * t := by
    apply (mul_le_mul_iff_right₀ hden).mp
    nlinarith only [hbase, hnumT]
  have htbig : (10 : ℝ) ^ 10 < t := EntryMargins.exp_740_gt_arithmetic_threshold.trans_le hlarge
  have hround : (2 : ℝ) < (2 / (10 : ℝ) ^ 10) * t := by nlinarith only [htbig]
  refine ⟨hlow, ?_⟩
  nlinarith only [hsCast, hcUpper, h2base, hround, htpos]

end HadwigerConstant.Arithmetic.RootedTargetParameters
