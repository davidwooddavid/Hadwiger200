import HadwigerConstant.Arithmetic.IntermediateDensityMargins

/-!
# Uniform partition tail estimates in the intermediate range

The two Hoeffding exponents dominate the same n/50000 rate. An exact
Taylor comparison proves the full union bound for every n>=27exp(11),
without a floating-point endpoint or an unproved monotonicity claim.
-/

set_option autoImplicit false
namespace HadwigerConstant.Arithmetic.IntermediateDensity

theorem degree_tail_rate (n N : ℝ) (hn : 0 ≤ n) (hN : 1 < N)
    (hscale : (4 / 5 : ℝ) * n ≤ N) :
    Real.exp (-2 * ((1 / 250 : ℝ) * N) ^ 2 / (N - 1)) ≤
      Real.exp (-n / 50000) := by
  apply Real.exp_le_exp.mpr
  have hnUpper : n ≤ (5 / 4 : ℝ) * N := by linarith
  have hp := mul_le_mul_of_nonneg_right hnUpper (show 0 ≤ N - 1 by linarith)
  have hrate : n / 50000 ≤ 2 * ((1 / 250 : ℝ) * N) ^ 2 / (N - 1) := by
    apply (le_div_iff₀ (show 0 < N - 1 by linarith)).mpr
    nlinarith only [hp, sq_nonneg N, hN]
  simpa only [neg_div, neg_mul] using neg_le_neg hrate

theorem common_tail_rate (n t : ℝ) (ht : 1000 ≤ t) (hn : n ≤ 90 * t + 2) :
    Real.exp (-2 * ((39 / 100 : ℝ) * t) ^ 2 / ((1801 / 100 : ℝ) * t)) ≤
      Real.exp (-n / 50000) := by
  apply Real.exp_le_exp.mpr
  have ht0 : 0 < t := by linarith
  have hsmall : n / 50000 ≤ (1 / 100 : ℝ) * t := by linarith
  have hrate : (1 / 100 : ℝ) * t ≤
      2 * ((39 / 100 : ℝ) * t) ^ 2 / ((1801 / 100 : ℝ) * t) := by
    apply (le_div_iff₀ (by positivity : 0 < (1801 / 100 : ℝ) * t)).mpr
    nlinarith only [sq_nonneg t]
  simpa only [neg_div, neg_mul] using neg_le_neg (hsmall.trans hrate)

theorem common_mean_margin (n t r : ℝ) (ht : 1000 ≤ t) (hn : 27 * t ≤ n)
    (hr : n / 5 - 1 < r) :
    (539 / 100 : ℝ) * t < (27 * t - 2) * r / n := by
  have hn0 : 0 < n := by linarith
  have he : 0 < 27 * t - 2 := by linarith
  have hp := mul_lt_mul_of_pos_left hr he
  have hbase : ((54 / 10 : ℝ) * t - 14 / 10) * n ≤ (27 * t - 2) * (n / 5 - 1) := by
    nlinarith only [hn]
  have hmargin : (539 / 100 : ℝ) * t < (54 / 10 : ℝ) * t - 14 / 10 := by linarith
  have hm := mul_lt_mul_of_pos_right hmargin hn0
  apply (lt_div_iff₀ hn0).mpr
  linarith only [hp, hbase, hm]

theorem reserved_order_upper (n t r : ℝ) (ht : 1000 ≤ t)
    (hn : n ≤ 90 * t + 2) (hr : r ≤ n / 5) : r ≤ (1801 / 100 : ℝ) * t := by
  linarith

theorem exp_thirty_large : (5000000000000 : ℝ) < Real.exp 30 := by
  have hbase : (27 / 10 : ℝ) < Real.exp 1 := Real.exp_one_gt_d9.trans' (by norm_num)
  have hpow := pow_lt_pow_left₀ hbase (by norm_num : (0 : ℝ) ≤ 27 / 10)
    (by norm_num : (30 : ℕ) ≠ 0)
  have hexp : (27 / 10 : ℝ) ^ 30 < Real.exp 30 := by
    simpa only [← Real.exp_nat_mul, Nat.cast_ofNat, mul_one] using hpow
  exact (by norm_num : (5000000000000 : ℝ) < (27 / 10 : ℝ) ^ 30).trans hexp

theorem partition_union_bound_numeric (n : ℝ) (hn : 1500000 ≤ n) :
    2 * n ^ 2 * Real.exp (-n / 50000) < 1 := by
  let x := n / 50000
  let y := x - 30
  have hy : 0 ≤ y := by dsimp [y, x]; linarith
  have htaylor := Real.quadratic_le_exp_of_nonneg hy
  have hprod := mul_lt_mul_of_pos_right exp_thirty_large (Real.exp_pos y)
  have hident : Real.exp 30 * Real.exp y = Real.exp x := by
    rw [← Real.exp_add]
    congr 1
    dsimp [y]
    ring
  rw [hident] at hprod
  have htaylorScaled := mul_le_mul_of_nonneg_left htaylor (by norm_num : (0 : ℝ) ≤ 5000000000000)
  have hx : x = y + 30 := by dsimp [y]; ring
  have hcomparison : 5000000000 * x ^ 2 < 5000000000000 * (1 + y + y ^ 2 / 2) := by
    rw [hx]
    nlinarith only [hy, sq_nonneg y]
  have hlarge : 2 * n ^ 2 < Real.exp (n / 50000) := by
    have hcombined := hcomparison.trans_le htaylorScaled |>.trans hprod
    dsimp only [x] at hcombined
    nlinarith only [hcombined]
  have he := mul_lt_mul_of_pos_right hlarge (Real.exp_pos (-n / 50000))
  have hone : Real.exp (n / 50000) * Real.exp (-n / 50000) = 1 := by
    rw [← Real.exp_add]
    convert Real.exp_zero using 2 <;> ring
  rw [hone] at he
  exact he

/-- The exact global partition union bound stated in the manuscript. -/
theorem partition_union_bound (n : ℝ) (hn : 27 * Real.exp 11 ≤ n) :
    2 * n ^ 2 * Real.exp (-(1 / 50000 : ℝ) * n) < 1 := by
  have hbig : 1500000 ≤ n := by have := exp_eleven_large; linarith
  simpa only [show -(1 / 50000 : ℝ) * n = -n / 50000 by ring] using
    partition_union_bound_numeric n hbig

end HadwigerConstant.Arithmetic.IntermediateDensity
