import HadwigerConstant.Arithmetic.RootedTargetParameters

/-! The exact gamma_s and p0 estimates displayed in Lemma8.8. The proof
uses the paper's ceiling, logarithm comparison and Taylor error bound. -/

set_option autoImplicit false
namespace HadwigerConstant.Arithmetic.RootedTargetParameters
open scoped Classical

/-- A cleared-denominator form of gamma_s<=.601t/(log t)^(3/2), together
with a slightly stronger linear estimate needed to absorb rounding p0. -/
theorem target_gamma_bounds (t : ℕ) (hlarge : Real.exp 740 ≤ (t : ℝ)) :
    0 < targetGamma t ∧
      targetGamma t * (Real.log t * Real.sqrt (Real.log t)) < (601 / 1000 : ℝ) * t ∧
      targetGamma t < (301 / (10 : ℝ) ^ 7) * t := by
  have htpos : 0 < (t : ℝ) := (Real.exp_pos _).trans_le hlarge
  have hlog := (Districts.large_t_domain hlarge).2
  let u := Real.log (t : ℝ)
  have hu : 740 ≤ u := hlog
  have hu0 : 0 < u := by linarith
  obtain ⟨hs4, hsUpper⟩ := small_clique_bounds t hlarge
  have hspos : 0 < (smallCliqueSize t : ℝ) := by exact_mod_cast (show 0 < smallCliqueSize t by omega)
  have hs1 : (1 : ℝ) < smallCliqueSize t := by exact_mod_cast (show 1 < smallCliqueSize t by omega)
  have hst : (smallCliqueSize t : ℝ) < t := by nlinarith only [hsUpper, htpos]
  have hlogs : Real.log (smallCliqueSize t : ℝ) ≤ u := Real.log_le_log hspos hst.le
  have hgpos : 0 < targetGamma t := by
    unfold targetGamma
    exact mul_pos (mul_pos (by norm_num) hspos) (Real.sqrt_pos.mpr (Real.log_pos hs1))
  have hg : targetGamma t ≤ 30 * (smallCliqueSize t : ℝ) * Real.sqrt u := by
    unfold targetGamma
    exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hlogs) (by positivity)
  have hgs : targetGamma t * (u * Real.sqrt u) ≤ 30 * (smallCliqueSize t : ℝ) * u ^ 2 := by
    calc
      targetGamma t * (u * Real.sqrt u) ≤
          (30 * (smallCliqueSize t : ℝ) * Real.sqrt u) * (u * Real.sqrt u) :=
        mul_le_mul_of_nonneg_right hg (by positivity)
      _ = 30 * (smallCliqueSize t : ℝ) * u * (Real.sqrt u) ^ 2 := by ring
      _ = 30 * (smallCliqueSize t : ℝ) * u ^ 2 := by rw [Real.sq_sqrt hu0.le]; ring
  let base := (t : ℝ) / (100 * u ^ 2)
  have hden : 0 < 100 * u ^ 2 := by positivity
  have hbase : base * (100 * u ^ 2) = (t : ℝ) := div_mul_cancel₀ _ hden.ne'
  have hceil := Nat.ceil_lt_add_one (show 0 ≤ base by dsimp [base]; positivity)
  have hsCast : (smallCliqueSize t : ℝ) = 2 * (⌈base⌉₊ : ℝ) := by
    simp only [smallCliqueSize, Nat.cast_mul, Nat.cast_ofNat]
    rfl
  have hsLt : (smallCliqueSize t : ℝ) < 2 * base + 2 := by linarith
  have hsMul := mul_lt_mul_of_pos_right hsLt (show 0 < 30 * u ^ 2 by positivity)
  have hsWeight : 30 * (smallCliqueSize t : ℝ) * u ^ 2 < (3 / 5 : ℝ) * t + 60 * u ^ 2 := by
    nlinarith only [hsMul, hbase]
  have h60000 : 60000 * u ^ 2 ≤ (t : ℝ) := by
    simpa only [u, Real.exp_log htpos] using sixty_thousand_sq_le_exp hu
  have hscaled : targetGamma t * (u * Real.sqrt u) < (601 / 1000 : ℝ) * t := by linarith
  have hsqrt27 : (27 : ℝ) < Real.sqrt u := by
    have hsq := Real.sq_sqrt hu0.le
    have hn := Real.sqrt_nonneg u
    nlinarith only [hsq, hn, hu]
  have hdenLower : (19980 : ℝ) < u * Real.sqrt u := by
    have h := mul_lt_mul_of_pos_left hsqrt27 hu0
    nlinarith only [h, hu]
  have hlow := mul_le_mul_of_nonneg_left hdenLower.le hgpos.le
  refine ⟨hgpos, hscaled, ?_⟩
  nlinarith only [hlow, hscaled, htpos]

/-- The real-power form in the source display. -/
theorem target_gamma_rpow (t : ℕ) (hlarge : Real.exp 740 ≤ (t : ℝ)) :
    targetGamma t < (601 / 1000 : ℝ) * t / (Real.log t) ^ (3 / 2 : ℝ) := by
  have hlog := (Districts.large_t_domain hlarge).2
  have hu : 0 < Real.log (t : ℝ) := by linarith
  have hpow : (Real.log t) ^ (3 / 2 : ℝ) = Real.log t * Real.sqrt (Real.log t) := by
    rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hu,
      Real.rpow_one, Real.sqrt_eq_rpow]
  apply (lt_div_iff₀ (Real.rpow_pos_of_pos hu _)).mpr
  rw [hpow]
  exact (target_gamma_bounds t hlarge).2.1

/-- The exact integer sampling size satisfies the source's strict linear
bound, including the two units of ceiling/definition rounding. -/
theorem target_p0_bounds (t : ℕ) (hlarge : Real.exp 740 ≤ (t : ℝ)) :
    2 ≤ targetP0 t ∧ (targetP0 t : ℝ) < (31 / 10000 : ℝ) * t := by
  obtain ⟨hgpos, _, hgupper⟩ := target_gamma_bounds t hlarge
  have hcLower : 100 * targetGamma t ≤ (⌈100 * targetGamma t⌉₊ : ℝ) := Nat.le_ceil _
  have hcpos : 0 < ⌈100 * targetGamma t⌉₊ := by
    exact_mod_cast (show (0 : ℝ) < (⌈100 * targetGamma t⌉₊ : ℝ) by linarith)
  have hcUpper := Nat.ceil_lt_add_one (show 0 ≤ 100 * targetGamma t by positivity)
  have hpUpper : (targetP0 t : ℝ) < 100 * targetGamma t + 2 := by
    unfold targetP0
    push_cast
    linarith
  have htbig : (10 : ℝ) ^ 10 < t := EntryMargins.exp_740_gt_arithmetic_threshold.trans_le hlarge
  refine ⟨by unfold targetP0; omega, ?_⟩
  nlinarith only [hpUpper, hgupper, htbig]

end HadwigerConstant.Arithmetic.RootedTargetParameters
