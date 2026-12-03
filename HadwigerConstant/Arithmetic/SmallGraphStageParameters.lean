import HadwigerConstant.Arithmetic.SmallGraphCoefficient
import HadwigerConstant.Arithmetic.SmallGraphConcentration

/-!
# Stage bounds used by small-graph concentration

These are the actual stage parameters in `sg:thinning` and the proof of
`sg:concentration`. In particular `φ β = 1000001`, and ceilings are natural
ceilings of the real quantities displayed in the manuscript.
-/

namespace HadwigerConstant.Arithmetic.SmallGraphStageParameters

open SmallGraphCoefficient SmallGraphConcentration

noncomputable section

set_option maxHeartbeats 3000000

/-- The stage bound `r_j` from `sg:constants`. -/
def stageR (j : ℕ) (t : ℝ) : ℝ :=
  if j = 0 then 2 * t else if j = 1 then rhoOne * t else rhoTwo * t / 9 ^ (j - 2)

/-- The stage ratio `y_j` from `sg:constants`. -/
def stageY (j : ℕ) (t : ℝ) : ℝ := max 1 (t / stageR j t)

/-- The actual projective-plane order `d_j` from `sg:constants`. -/
def stageD (j : ℕ) : ℕ := if j = 0 then 11 else if j = 1 then 83 else 9 ^ (j + 1)

/-- The actual number `q_j` of copies from `sg:constants`. -/
def stageQ (j : ℕ) : ℕ := stageD j ^ 2 + stageD j + 1

/-- The coefficient in the actual sample count of `sg:thinning`. -/
def sampleCoefficient (j : ℕ) (y : ℝ) : ℝ :=
  if j = 0 then stageZeroCoefficient else if j = 1 then stageOneCoefficient
  else laterStageCoefficient + 2 * Real.log y

/-- The actual sample count `N` in `sg:thinning`. -/
def stageN (j : ℕ) (t : ℝ) : ℕ :=
  Nat.ceil (1000001 * stageR j t * sampleCoefficient j (stageY j t))

/-- The actual sample-size bound `σ` in `sg:thinning`. -/
def stageSigma (j : ℕ) (t n : ℝ) : ℕ := Nat.ceil (1000000 * n / stageR j t)

/-- The constant `B₁` used in `sg:concentration`. -/
def sampleBoundCoefficient : ℝ :=
  1000001 * (laterStageCoefficient + 2) / Real.log 2 + 1

/-- The constant `A₀` used in `sg:concentration`. -/
def productBoundCoefficient : ℝ := 2 * 1029 * sampleBoundCoefficient

/-- The manuscript's upper bound on `B₁`, certified with mathlib's logarithm bounds. -/
theorem sampleBoundCoefficient_lt : sampleBoundCoefficient < 17500000 := by
  have hlog := Real.log_two_gt_d9
  have hpos : 0 < Real.log 2 := by linarith
  have hdiv : 1000001 * (laterStageCoefficient + 2) / Real.log 2 < 17499999 := by
    apply (div_lt_iff₀ hpos).mpr
    norm_num [laterStageCoefficient] at ⊢
    linarith
  dsimp [sampleBoundCoefficient]
  linarith

/-- The positive coefficient `A₀` has the manuscript's advertised upper bound. -/
theorem productBoundCoefficient_bounds :
    0 < productBoundCoefficient ∧ productBoundCoefficient < 6 * 10 ^ 10 := by
  have hlog : 0 < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hB : 0 < sampleBoundCoefficient := by
    dsimp [sampleBoundCoefficient]
    norm_num [laterStageCoefficient]
    positivity
  constructor
  · dsimp [productBoundCoefficient]
    positivity
  · have h := sampleBoundCoefficient_lt
    dsimp [productBoundCoefficient]
    linarith

/-- Every actual fractional stage bound is positive. -/
theorem stageR_pos {t : ℝ} (ht : 0 < t) (j : ℕ) : 0 < stageR j t := by
  unfold stageR
  split_ifs <;> norm_num [rhoOne, rhoTwo] <;> positivity

/-- The ratio `y` is at least one in every stage. -/
theorem one_le_stageY (j : ℕ) (t : ℝ) : 1 ≤ stageY j t := le_max_left _ _

/-- The identity used to compare `r`, `t` and `y` in all stages. -/
theorem stageR_mul_stageY {t : ℝ} (ht : 0 < t) (j : ℕ) :
    stageR j t * stageY j t = max (stageR j t) t := by
  rw [stageY, mul_max_of_nonneg _ _ (stageR_pos ht j).le]
  simp only [mul_one]
  congr 1
  field_simp [(stageR_pos ht j).ne']

/-- Every stage satisfies the lower bound `r ≥ t/y` used in concentration. -/
theorem div_stageY_le_stageR {t : ℝ} (ht : 0 < t) (j : ℕ) :
    t / stageY j t ≤ stageR j t := by
  apply (div_le_iff₀ (lt_of_lt_of_le zero_lt_one (one_le_stageY j t))).mpr
  rw [stageR_mul_stageY ht]
  exact le_max_right _ _

/-- The initial bound `2t` is an upper bound for every prescribed stage. -/
theorem stageR_le_two_mul {t : ℝ} (ht : 0 < t) (j : ℕ) : stageR j t ≤ 2 * t := by
  unfold stageR
  split_ifs
  · exact le_rfl
  · norm_num [rhoOne]
    nlinarith
  · have hpow : (1 : ℝ) ≤ 9 ^ (j - 2) := one_le_pow₀ (by norm_num)
    apply (div_le_iff₀ (by positivity : (0 : ℝ) < 9 ^ (j - 2))).mpr
    norm_num [rhoTwo]
    nlinarith

/-- The single product bound that includes the exceptional initial stage. -/
theorem stageR_mul_stageY_le {t : ℝ} (ht : 0 < t) (j : ℕ) :
    stageR j t * stageY j t ≤ 2 * t := by
  rw [stageR_mul_stageY ht]
  exact max_le (stageR_le_two_mul ht j) (by linarith)

/-- The lower stage cutoff implies the upper bound on `y` used in concentration. -/
theorem stageY_le_log {t : ℝ} (ht : 0 < t) (hu : 740 ≤ Real.log t) (j : ℕ)
    (hr : t / (10000 * Real.log t) ≤ stageR j t) :
    stageY j t ≤ 10000 * Real.log t := by
  have hu0 : 0 < 10000 * Real.log t := by linarith
  apply max_le (by linarith)
  apply (div_le_iff₀ (stageR_pos ht j)).mpr
  simpa only [mul_comm] using (div_le_iff₀ hu0).mp hr

/-- Throughout the retained stages, `r ≥ 2`. -/
theorem two_le_stageR {t : ℝ} (ht : 0 < t) (hu : 740 ≤ Real.log t) (j : ℕ)
    (hr : t / (10000 * Real.log t) ≤ stageR j t) : 2 ≤ stageR j t := by
  have he := twenty_thousand_mul_le_exp hu
  rw [Real.exp_log ht] at he
  have hu0 : 0 < 10000 * Real.log t := by linarith
  have hcut := (div_le_iff₀ hu0).mp hr
  nlinarith

/-- A common upper bound on all three sample coefficients in `sg:concentration`. -/
theorem sampleCoefficient_le_log (j : ℕ) {y : ℝ} (hy : 1 ≤ y) :
    sampleCoefficient j y ≤ (laterStageCoefficient + 2) / Real.log 2 * Real.log (2 * y) := by
  have hy0 : 0 < y := by linarith
  have hlogy : 0 ≤ Real.log y := Real.log_nonneg hy
  have hlog2 : 0 < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hlog2lt : Real.log 2 < 1 := by linarith [Real.log_two_lt_d9]
  rw [Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) hy0.ne']
  unfold sampleCoefficient
  split_ifs <;> rw [div_mul_eq_mul_div] <;> apply (le_div_iff₀ hlog2).mpr
  all_goals
    norm_num [stageZeroCoefficient, stageOneCoefficient, laterStageCoefficient] at ⊢
    nlinarith


/-- The lower coefficient bound needed for `N ≥ r` in concentration. -/
theorem one_le_sampleCoefficient (j : ℕ) {y : ℝ} (hy : 1 ≤ y) :
    1 ≤ sampleCoefficient j y := by
  have hlogy : 0 ≤ Real.log y := Real.log_nonneg hy
  unfold sampleCoefficient
  split_ifs <;> norm_num [stageZeroCoefficient, stageOneCoefficient, laterStageCoefficient]
  linarith

/-- The actual sample count is at least the fractional stage bound. -/
theorem stageR_le_stageN {t : ℝ} (ht : 0 < t) (j : ℕ) :
    stageR j t ≤ (stageN j t : ℝ) := by
  have hc := one_le_sampleCoefficient j (one_le_stageY j t)
  have hr := stageR_pos ht j
  apply (show stageR j t ≤ 1000001 * stageR j t *
    sampleCoefficient j (stageY j t) by nlinarith).trans
  exact Nat.le_ceil _

/-- The actual sample count satisfies the common `B₁ r log(2y)` bound. -/
theorem stageN_le_log {t : ℝ} (ht : 0 < t) (hu : 740 ≤ Real.log t) (j : ℕ)
    (hr : t / (10000 * Real.log t) ≤ stageR j t) :
    (stageN j t : ℝ) ≤ sampleBoundCoefficient * stageR j t * Real.log (2 * stageY j t) := by
  have hR := stageR_pos ht j
  have hR2 := two_le_stageR ht hu j hr
  have hy := one_le_stageY j t
  have hc := one_le_sampleCoefficient j hy
  have hclog := sampleCoefficient_le_log j hy
  have hlog2 := Real.log_two_gt_d9
  have hlog : Real.log 2 ≤ Real.log (2 * stageY j t) :=
    Real.log_le_log (by norm_num) (by linarith)
  have hround := (Nat.ceil_lt_add_one (show 0 ≤ 1000001 * stageR j t *
    sampleCoefficient j (stageY j t) by positivity)).le
  change (stageN j t : ℝ) ≤ _ at hround
  calc
    _ ≤ 1000001 * stageR j t * sampleCoefficient j (stageY j t) + 1 := hround
    _ ≤ 1000001 * stageR j t *
        ((laterStageCoefficient + 2) / Real.log 2 * Real.log (2 * stageY j t)) +
        stageR j t * Real.log (2 * stageY j t) := by
      have hmain := mul_le_mul_of_nonneg_left hclog (show 0 ≤ 1000001 * stageR j t by positivity)
      have htail : 1 ≤ stageR j t * Real.log (2 * stageY j t) := by
        nlinarith
      linarith
    _ = _ := by dsimp [sampleBoundCoefficient]; ring

/-- The natural ceiling defining `σ` has the upper bound in `sg:concentration`. -/
theorem stageSigma_le {t n : ℝ} (ht : 0 < t) (htone : 1 ≤ t) (hn0 : 0 ≤ n)
    (hn : n ≤ t ^ (6 / 5 : ℝ)) (j : ℕ) :
    (stageSigma j t n : ℝ) ≤ 1000001 * t ^ (1 / 5 : ℝ) * stageY j t := by
  have hR := stageR_pos ht j
  have hy := one_le_stageY j t
  have hb : 1 ≤ t ^ (1 / 5 : ℝ) := Real.one_le_rpow htone (by norm_num)
  have hry : t ≤ stageR j t * stageY j t := by
    rw [stageR_mul_stageY ht]
    exact le_max_right _ _
  have hpow : t ^ (6 / 5 : ℝ) = t * t ^ (1 / 5 : ℝ) := by
    calc
      _ = t ^ ((1 : ℝ) + 1 / 5) := by norm_num
      _ = t ^ (1 : ℝ) * t ^ (1 / 5 : ℝ) := Real.rpow_add ht _ _
      _ = _ := by rw [Real.rpow_one]
  have hratio : n / stageR j t ≤ t ^ (1 / 5 : ℝ) * stageY j t := by
    apply (div_le_iff₀ hR).mpr
    calc
      n ≤ t ^ (6 / 5 : ℝ) := hn
      _ = t * t ^ (1 / 5 : ℝ) := hpow
      _ ≤ (stageR j t * stageY j t) * t ^ (1 / 5 : ℝ) := by gcongr
      _ = _ := by ring
  have hround := (Nat.ceil_lt_add_one (show 0 ≤ 1000000 * n / stageR j t by positivity)).le
  change (stageSigma j t n : ℝ) ≤ _ at hround
  calc
    _ ≤ 1000000 * n / stageR j t + 1 := hround
    _ ≤ 1000000 * (t ^ (1 / 5 : ℝ) * stageY j t) +
        t ^ (1 / 5 : ℝ) * stageY j t := by
      have hmain := mul_le_mul_of_nonneg_left hratio (by norm_num : (0 : ℝ) ≤ 1000000)
      have htail : 1 ≤ t ^ (1 / 5 : ℝ) * stageY j t := by nlinarith
      simpa only [mul_div_assoc] using add_le_add hmain htail
    _ = _ := by ring


/-- The exact initial ratio. -/
theorem stageY_zero {t : ℝ} (ht : 0 < t) : stageY 0 t = 1 := by
  have heq : t / (2 * t) = (1 / 2 : ℝ) := by field_simp
  norm_num [stageY, stageR, heq]

/-- The exact ratio at stage one. -/
theorem stageY_one {t : ℝ} (ht : 0 < t) : stageY 1 t = 1 / rhoOne := by
  have heq : t / (rhoOne * t) = 1 / rhoOne := by
    field_simp [(by norm_num [rhoOne] : rhoOne ≠ 0), ht.ne']
  simp only [stageY, stageR, show (1 : ℕ) ≠ 0 by decide, if_false, if_true, heq]
  exact max_eq_right (by norm_num [rhoOne])

/-- The exact ratio at every later stage. -/
theorem stageY_later {t : ℝ} (ht : 0 < t) (j : ℕ) :
    stageY (j + 2) t = (9 : ℝ) ^ j / rhoTwo := by
  have hp : (1 : ℝ) ≤ 9 ^ j := one_le_pow₀ (by norm_num)
  have heq : t / (rhoTwo * t / 9 ^ j) = (9 : ℝ) ^ j / rhoTwo := by
    field_simp [(by norm_num [rhoTwo] : rhoTwo ≠ 0), ht.ne']
  simp only [stageY, stageR, show j + 2 ≠ 0 by omega, if_false,
    show j + 2 ≠ 1 by omega, Nat.add_sub_cancel, heq]
  apply max_eq_right
  apply (le_div_iff₀ (by norm_num [rhoTwo] : 0 < rhoTwo)).mpr
  norm_num [rhoTwo]
  linarith

/-- The actual projective-plane copy counts satisfy the bound used in
`sg:concentration`, including both exceptional initial stages. -/
theorem stageQ_le {t : ℝ} (ht : 0 < t) (j : ℕ) :
    (stageQ j : ℝ) ≤ 1029 * (stageY j t) ^ 2 := by
  rcases j with _ | _ | j
  · rw [stageY_zero ht]
    norm_num [stageQ, stageD]
  · rw [stageY_one ht]
    norm_num [stageQ, stageD, rhoOne]
  · rw [stageY_later ht]
    have hd : (stageD (j + 2) : ℝ) = 729 * (9 : ℝ) ^ j := by
      simp only [stageD, show j + 2 ≠ 0 by omega, if_false, show j + 2 ≠ 1 by omega]
      rw [show j + 2 + 1 = j + 3 by omega, pow_add]
      norm_num
      ring
    have hp : (1 : ℝ) ≤ 9 ^ j := one_le_pow₀ (by norm_num)
    have hp2 : (9 : ℝ) ^ j ≤ ((9 : ℝ) ^ j) ^ 2 := by nlinarith
    dsimp [stageQ]
    push_cast
    rw [hd]
    norm_num [rhoTwo]
    nlinarith [sq_nonneg ((9 : ℝ) ^ j)]

/-- Every stage has at least one copy. -/
theorem one_le_stageQ (j : ℕ) : 1 ≤ stageQ j := by dsimp [stageQ]; omega

/-- The actual rounded parameters satisfy the common `A₀ t y log(2y)`
product bound used in `sg:concentration`. -/
theorem stageQ_mul_stageN_le {t : ℝ} (ht : 0 < t) (hu : 740 ≤ Real.log t) (j : ℕ)
    (hr : t / (10000 * Real.log t) ≤ stageR j t) :
    (stageQ j : ℝ) * stageN j t ≤
      productBoundCoefficient * t * stageY j t * Real.log (2 * stageY j t) := by
  have hq := stageQ_le ht j
  have hN := stageN_le_log ht hu j hr
  have hRy := stageR_mul_stageY_le ht j
  have hy := one_le_stageY j t
  have hR := (stageR_pos ht j).le
  have hB : 0 ≤ sampleBoundCoefficient := by
    dsimp [sampleBoundCoefficient]
    have hlog : 0 < Real.log 2 := by linarith [Real.log_two_gt_d9]
    norm_num [laterStageCoefficient]
    positivity
  have hlog : 0 ≤ Real.log (2 * stageY j t) := Real.log_nonneg (by linarith)
  calc
    _ ≤ (1029 * stageY j t ^ 2) *
        (sampleBoundCoefficient * stageR j t * Real.log (2 * stageY j t)) := by gcongr
    _ = (1029 * sampleBoundCoefficient * stageY j t * Real.log (2 * stageY j t)) *
        (stageR j t * stageY j t) := by ring
    _ ≤ (1029 * sampleBoundCoefficient * stageY j t * Real.log (2 * stageY j t)) *
        (2 * t) := mul_le_mul_of_nonneg_left hRy (by positivity)
    _ = _ := by dsimp [productBoundCoefficient]; ring


/-- The stage cutoff domain is contained in `t ≥ 1`. -/
theorem one_le_t {t : ℝ} (ht : 0 < t) (hu : 740 ≤ Real.log t) : 1 ≤ t := by
  have h := Real.exp_le_exp.mpr (show 0 ≤ Real.log t by linarith)
  simpa only [Real.exp_zero, Real.exp_log ht] using h

/-- The actual ceiling `σ` is positive when `n ≥ 1`. -/
theorem stageSigma_pos {t n : ℝ} (ht : 0 < t) (hn : 1 ≤ n) (j : ℕ) :
    0 < stageSigma j t n := by
  apply Nat.ceil_pos.mpr
  exact div_pos (by linarith) (stageR_pos ht j)

/-- The actual sample-size ceiling satisfies `n ≤ r σ`. -/
theorem n_le_stageR_mul_stageSigma {t n : ℝ} (ht : 0 < t) (hn : 0 ≤ n) (j : ℕ) :
    n ≤ stageR j t * stageSigma j t n := by
  have hR := stageR_pos ht j
  have hceil : 1000000 * n / stageR j t ≤ (stageSigma j t n : ℝ) := Nat.le_ceil _
  have hsmall : n / stageR j t ≤ 1000000 * n / stageR j t := by
    apply div_le_div_of_nonneg_right _ hR.le
    linarith
  have h := (div_le_iff₀ hR).mp (hsmall.trans hceil)
  simpa only [mul_comm] using h

/-- The number of independent samples in every nonempty family of copies
is positive. -/
theorem stage_sample_product_pos {t : ℝ} (ht : 0 < t) (j m : ℕ) (hm : 1 ≤ m) :
    0 < (m : ℝ) * stageN j t := by
  have hN := (stageR_pos ht j).trans_le (stageR_le_stageN ht j)
  have hmR : (0 : ℝ) < m := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hm)
  exact mul_pos hmR hN

/-- The complete numerical conclusion of `sg:concentration` for any
nonempty family of at most the actual stage's `q` independent copies. -/
theorem stage_tail_factor_le {t n δ' : ℝ} (ht : 0 < t) (hu : 740 ≤ Real.log t)
    (hn1 : 1 ≤ n) (hn : n ≤ t ^ (6 / 5 : ℝ)) (j m : ℕ)
    (hm : 1 ≤ m) (hmq : m ≤ stageQ j)
    (hr : t / (10000 * Real.log t) ≤ stageR j t) (hδ : deviation ≤ δ') :
    2 * Real.exp (-(δ' * stageR j t) ^ 2 /
      (10 * (m : ℝ) * stageN j t * (stageSigma j t n : ℝ) ^ 2)) ≤
      2 * Real.exp (-t ^ (1 / 3 : ℝ)) := by
  have hy := one_le_stageY j t
  have hyupper := stageY_le_log ht hu j hr
  have hA := productBoundCoefficient_bounds
  have hσ := stageSigma_le ht (one_le_t ht hu) (show 0 ≤ n by linarith) hn j
  have hσpos : (0 : ℝ) < stageSigma j t n := by exact_mod_cast stageSigma_pos ht hn1 j
  have hM := stage_sample_product_pos ht j m hm
  have hMupper : (m : ℝ) * stageN j t ≤ productBoundCoefficient * t * stageY j t *
      Real.log (2 * stageY j t) := by
    apply (mul_le_mul_of_nonneg_right (show (m : ℝ) ≤ stageQ j by exact_mod_cast hmq)
      (Nat.cast_nonneg (stageN j t))).trans
    exact stageQ_mul_stageN_le ht hu j hr
  have hbound := concentration_exponent_bound ht hu hy hyupper hA.1.le hA.2.le
    hM hσpos hMupper hσ (div_stageY_le_stageR ht j)
  have hδ0 : 0 ≤ deviation := by norm_num [deviation]
  have hR0 := (stageR_pos ht j).le
  have hsquares : (deviation * stageR j t) ^ 2 ≤ (δ' * stageR j t) ^ 2 := by gcongr
  have hden : 0 < 10 * (m : ℝ) * stageN j t * (stageSigma j t n : ℝ) ^ 2 := by
    have hmR : (0 : ℝ) < m := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hm)
    have hN := (stageR_pos ht j).trans_le (stageR_le_stageN ht j)
    positivity
  have hratio : t ^ (1 / 3 : ℝ) ≤ (δ' * stageR j t) ^ 2 /
      (10 * (m : ℝ) * stageN j t * (stageSigma j t n : ℝ) ^ 2) := by
    apply hbound.trans
    simpa only [mul_pow, mul_assoc] using div_le_div_of_nonneg_right hsquares hden.le
  apply mul_le_mul_of_nonneg_left _ (by norm_num : (0 : ℝ) ≤ 2)
  apply Real.exp_le_exp.mpr
  rw [neg_div]
  exact neg_le_neg hratio

end

end HadwigerConstant.Arithmetic.SmallGraphStageParameters
