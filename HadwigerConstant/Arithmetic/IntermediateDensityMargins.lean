import HadwigerConstant.Arithmetic.IntermediateDensityRows

/-!
# Fixed-size margins for the intermediate-density construction

The literal row ranges give enough vertices for all branch blocks and
a uniform degree slack. Integer ceiling errors are included. A rational
power comparison controls the disjoint-sampling denominator directly.
-/

set_option autoImplicit false
namespace HadwigerConstant.Arithmetic.IntermediateDensity

theorem exp_eleven_large : (1500000 / 27 : ℝ) < Real.exp 11 := by
  have hbase : (27 / 10 : ℝ) < Real.exp 1 := Real.exp_one_gt_d9.trans' (by norm_num)
  have hpow := pow_lt_pow_left₀ hbase (by norm_num : (0 : ℝ) ≤ 27 / 10)
    (by norm_num : (11 : ℕ) ≠ 0)
  have hexp : (27 / 10 : ℝ) ^ 11 < Real.exp 11 := by
    simpa only [← Real.exp_nat_mul, Nat.cast_ofNat, mul_one] using hpow
  exact (by norm_num : (1500000 / 27 : ℝ) < (27 / 10 : ℝ) ^ 11).trans hexp

theorem branch_count_bounds (t : ℕ) (ht : Real.exp 11 ≤ (t : ℝ)) :
    let q := ⌈(51 / 50 : ℝ) * t⌉₊
    (q : ℝ) ≤ (1021 / 1000 : ℝ) * t ∧
      (t : ℝ) < (q : ℝ) - (9 / 1000 : ℝ) * t := by
  dsimp only
  have htbig := exp_eleven_large.trans_le ht
  have hceil := Nat.ceil_lt_add_one (show 0 ≤ (51 / 50 : ℝ) * t by positivity)
  have hceilLower := Nat.le_ceil ((51 / 50 : ℝ) * t)
  constructor <;> linarith

theorem row_branch_capacity (r : Arithmetic.IntermediateDensityRow) (n t N q : ℝ)
    (ht : 0 ≤ t) (hn : 27 * t ≤ n) (hN : (4 / 5 : ℝ) * n ≤ N)
    (hr : rowRange r n t) (hq : q ≤ (1021 / 1000 : ℝ) * t) :
    (rowB r : ℝ) * q ≤ N := by
  fin_cases r
  · norm_num [rowRange, rowB] at hr ⊢
    linarith
  · norm_num [rowRange, rowB] at hr ⊢
    rcases hr with ⟨hr, hr'⟩
    linarith
  · norm_num [rowRange, rowB] at hr ⊢
    rcases hr with ⟨hr, hr'⟩
    linarith
  · norm_num [rowRange, rowB] at hr ⊢
    linarith

/-- The row-dependent degree slack, with the division by n cleared. -/
theorem row_degree_mean_margin (r : Arithmetic.IntermediateDensityRow) (n t : ℝ)
    (ht : 1000 ≤ t) (hn : 27 * t ≤ n) (hupper : n ≤ 90 * t + 2)
    (hr : rowRange r n t) :
    (rowP r + 1 / 250) * n < (n + 27 * t) / 2 - 2 := by
  fin_cases r
  · norm_num [rowRange, rowP] at hr ⊢
    linarith
  · norm_num [rowRange, rowP] at hr ⊢
    rcases hr with ⟨hr, hr'⟩
    linarith
  · norm_num [rowRange, rowP] at hr ⊢
    rcases hr with ⟨hr, hr'⟩
    linarith
  · norm_num [rowRange, rowP] at hr ⊢
    linarith

set_option maxRecDepth 4000 in
/-- The exact denominator correction for a second disjoint b-set.
The source's much smaller logarithmic estimate is not needed to obtain2. -/
theorem disjoint_sampling_ratio (N : ℝ) (b : ℕ) (hN : 1000000 ≤ N) (hb : b ≤ 35) :
    0 < N - b ∧ (N / (N - b)) ^ b < 2 := by
  have hbR : (b : ℝ) ≤ 35 := by exact_mod_cast hb
  have hden : 0 < N - b := by linarith
  have hratio : N / (N - b) ≤ (20001 / 20000 : ℝ) := by
    apply (div_le_iff₀ hden).mpr
    nlinarith only [hN, hbR]
  have hnonneg : 0 ≤ N / (N - b) := by positivity
  have hp := pow_le_pow_left₀ hnonneg hratio b
  have hp35 := pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 20001 / 20000) hb
  refine ⟨hden, (hp.trans hp35).trans_lt ?_⟩
  norm_num

theorem disjoint_sampling_ratio_at_source (N : ℝ) (b : ℕ)
    (hN : (108 / 5 : ℝ) * Real.exp 11 ≤ N) (hb : b ≤ 35) :
    0 < N - b ∧ (N / (N - b)) ^ b < 2 := by
  apply disjoint_sampling_ratio N b _ hb
  have := exp_eleven_large
  linarith

end HadwigerConstant.Arithmetic.IntermediateDensity
