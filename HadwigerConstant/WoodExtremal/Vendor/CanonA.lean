import HadwigerConstant.WoodExtremal.Vendor.Canonical

/-!
# The condition on `A_p` for the canonical threshold data (proof of Lemma 13)

Fact (H6) is used in the form
`2^{-k*-1} β/((1 - β) p^-) + (k* + 2)² (1/√2)^{k*+1} (1/2)^{(k*-1)(k*+1)} ≤ 1/2`,
which is the same number as in the paper, since `2^{-(k*+1)(k* - 1/2)} = (1/√2)^{k*+1} 2^{-(k*-1)(k*+1)}`.
-/

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace KtMinor45

open Finset Real

/-- `(1 + 1/k)^k < e`. -/
lemma one_add_inv_pow_lt_e {k : ℕ} (hk : 1 ≤ k) : (1 + 1 / (k : ℝ)) ^ k < Real.exp 1 := by
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have h1 : 1 + 1 / (k : ℝ) < Real.exp (1 / k) := by
    have := Real.add_one_lt_exp (x := 1 / (k : ℝ)) (by positivity)
    linarith
  calc (1 + 1 / (k : ℝ)) ^ k < Real.exp (1 / k) ^ k :=
        pow_lt_pow_left₀ h1 (by positivity) (by omega)
    _ = Real.exp 1 := by rw [← Real.exp_nat_mul]; congr 1; field_simp

/-- `(k' + 1 + d)/(k' + 1) ≤ (1 + 1/(k'+1))^d`. -/
lemma bern_ratio (k' d : ℕ) : ((k' + 1 + d : ℕ) : ℝ) / ((k' + 1 : ℕ) : ℝ) ≤ (1 + 1 / ((k' + 1 : ℕ) : ℝ)) ^ d := by
  have hpos : (0 : ℝ) < ((k' + 1 : ℕ) : ℝ) := by positivity
  have h := one_add_mul_le_pow (a := 1 / ((k' + 1 : ℕ) : ℝ)) (by
    have : (0 : ℝ) ≤ 1 / ((k' + 1 : ℕ) : ℝ) := by positivity
    linarith) d
  calc ((k' + 1 + d : ℕ) : ℝ) / ((k' + 1 : ℕ) : ℝ) = 1 + d * (1 / ((k' + 1 : ℕ) : ℝ)) := by
        field_simp; push_cast; ring
    _ ≤ _ := h

/-- `∑_{q=1}^{p-1} β^{p-q} ≤ β/(1-β)`. -/
lemma geom_Ico_le {β : ℝ} (h0 : 0 ≤ β) (h1 : β < 1) (p : ℕ) :
    ∑ q ∈ Ico 1 p, β ^ (p - q) ≤ β / (1 - β) := by
  have hreidx : ∑ q ∈ Ico 1 p, β ^ (p - q) = ∑ d ∈ range (p - 1), β ^ (d + 1) := by
    rw [← sum_range_reflect]
    rw [sum_Ico_eq_sum_range]
    apply sum_congr rfl; intro d hd; rw [mem_range] at hd; congr 1; omega
  rw [hreidx]
  have : ∑ d ∈ range (p - 1), β ^ (d + 1) = β * ∑ d ∈ range (p - 1), β ^ d := by
    rw [mul_sum]; apply sum_congr rfl; intro d _; ring
  rw [this, geom_sum_eq h1.ne]
  have hb : 0 < 1 - β := by linarith
  have e1 : (β ^ (p - 1) - 1) / (β - 1) = (1 - β ^ (p - 1)) / (1 - β) := by
    rw [← neg_div_neg_eq]; ring_nf
  rw [e1, mul_div_assoc']
  apply div_le_div_of_nonneg_right _ hb.le
  have := pow_nonneg h0 (p - 1)
  nlinarith


/-- `β(k) = (1 + 1/k)(1 + 1/(k+1))/2`. -/
noncomputable def betaK (k : ℕ) : ℝ := (1 + 1 / (k : ℝ)) * (1 + 1 / ((k : ℝ) + 1)) / 2

lemma betaK_anti {k k' : ℕ} (hk : 1 ≤ k) (hkk : k ≤ k') : betaK k' ≤ betaK k := by
  unfold betaK
  have h1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have h2 : (k : ℝ) ≤ k' := by exact_mod_cast hkk
  have e1 : 1 / (k' : ℝ) ≤ 1 / k := one_div_le_one_div_of_le (by linarith) h2
  have e2 : 1 / ((k' : ℝ) + 1) ≤ 1 / ((k : ℝ) + 1) := one_div_le_one_div_of_le (by linarith) (by linarith)
  have p1 : 0 ≤ 1 / (k' : ℝ) := by positivity
  have p2 : 0 ≤ 1 / ((k' : ℝ) + 1) := by positivity
  apply div_le_div_of_nonneg_right _ (by norm_num)
  apply mul_le_mul (by linarith) (by linarith) (by linarith) (by positivity)

lemma betaK_nonneg (k : ℕ) : 0 ≤ betaK k := by unfold betaK; positivity

lemma betaK_lt_one {k : ℕ} (hk : 4 ≤ k) : betaK k < 1 := by
  have := betaK_anti (show 1 ≤ 4 by norm_num) hk
  have h4 : betaK 4 = 3 / 4 := by unfold betaK; norm_num
  linarith

/-- The term `q = p` of the first sum. -/
lemma A1_bound {k : ℕ} (hk : 2 ≤ k) {h_ bp Pk M x : ℝ} (hh : 0 < h_) (hbp0 : 0 ≤ bp)
    (hbpP : bp ≤ Pk) (hPk : h_ * Pk ^ (k ^ 2 - 1) = qk k / (2 * Real.exp 1))
    (hM : (k : ℝ) + 1 ≤ M) (hx : 0 ≤ x) :
    ((k : ℝ) + 1) * (bp ^ k * ((1 + 1 / (k : ℝ)) ^ k *
      (h_ * (bp ^ ((k - 1) * k - 1) - x) / (((((k - 1) * k : ℕ) : ℝ) - 1) * M)))) < 1 / 2 := by
  have hq := qk_pos hk
  have hη : ((((k - 1) * k : ℕ) : ℝ) - 1) = qk k := by
    unfold qk; push_cast [Nat.cast_sub (show 1 ≤ k by omega)]; ring
  rw [hη]
  have hM0 : 0 < M := by have : (0 : ℝ) ≤ k := by positivity
                         linarith
  have hk1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have hc : 0 < (1 + 1 / (k : ℝ)) ^ k := by positivity
  have hexp : bp ^ k * bp ^ ((k - 1) * k - 1) = bp ^ (k ^ 2 - 1) := by
    rw [← pow_add]; congr 1
    have : (k - 1) * k = k * k - k := by rw [Nat.sub_mul, one_mul]
    rw [this, sq]
    have : 2 * k ≤ k * k := Nat.mul_le_mul_right k hk
    omega
  have hbpow : bp ^ (k ^ 2 - 1) ≤ Pk ^ (k ^ 2 - 1) := pow_le_pow_left₀ hbp0 hbpP _
  have he := one_add_inv_pow_lt_e (show 1 ≤ k by omega)
  have hE : 0 < Real.exp 1 := Real.exp_pos 1
  -- drop `x`
  have step1 : ((k : ℝ) + 1) * (bp ^ k * ((1 + 1 / (k : ℝ)) ^ k *
      (h_ * (bp ^ ((k - 1) * k - 1) - x) / (qk k * M)))) ≤
      (1 + 1 / (k : ℝ)) ^ k * (h_ * bp ^ (k ^ 2 - 1) / qk k) := by
    rw [← hexp]
    have hbk : 0 ≤ bp ^ k := pow_nonneg hbp0 k
    have : ((k : ℝ) + 1) * (bp ^ k * ((1 + 1 / (k : ℝ)) ^ k *
        (h_ * (bp ^ ((k - 1) * k - 1) - x) / (qk k * M)))) =
        (1 + 1 / (k : ℝ)) ^ k * (h_ * (bp ^ k * (bp ^ ((k - 1) * k - 1) - x)) / qk k) *
          (((k : ℝ) + 1) / M) := by
      field_simp
    rw [this]
    have hr : ((k : ℝ) + 1) / M ≤ 1 := by rw [div_le_one hM0]; exact hM
    have hnum : 0 ≤ (1 + 1 / (k : ℝ)) ^ k * (h_ * (bp ^ k * (bp ^ ((k - 1) * k - 1) - x)) / qk k) ∨
        (1 + 1 / (k : ℝ)) ^ k * (h_ * (bp ^ k * (bp ^ ((k - 1) * k - 1) - x)) / qk k) < 0 := le_or_gt _ _
    have hle : (1 + 1 / (k : ℝ)) ^ k * (h_ * (bp ^ k * (bp ^ ((k - 1) * k - 1) - x)) / qk k) ≤
        (1 + 1 / (k : ℝ)) ^ k * (h_ * (bp ^ k * bp ^ ((k - 1) * k - 1)) / qk k) := by
      apply mul_le_mul_of_nonneg_left _ hc.le
      apply div_le_div_of_nonneg_right _ (by linarith)
      apply mul_le_mul_of_nonneg_left _ hh.le
      nlinarith
    rcases hnum with hnum | hnum
    · calc _ ≤ (1 + 1 / (k : ℝ)) ^ k * (h_ * (bp ^ k * (bp ^ ((k - 1) * k - 1) - x)) / qk k) * 1 :=
            mul_le_mul_of_nonneg_left hr hnum
        _ ≤ _ := by rw [mul_one]; exact hle
    · have : 0 ≤ (1 + 1 / (k : ℝ)) ^ k * (h_ * (bp ^ k * bp ^ ((k - 1) * k - 1)) / qk k) := by
        positivity
      have h3 : 0 ≤ ((k : ℝ) + 1) / M := by positivity
      nlinarith
  calc _ ≤ (1 + 1 / (k : ℝ)) ^ k * (h_ * bp ^ (k ^ 2 - 1) / qk k) := step1
    _ ≤ (1 + 1 / (k : ℝ)) ^ k * (h_ * Pk ^ (k ^ 2 - 1) / qk k) := by
        apply mul_le_mul_of_nonneg_left _ hc.le
        apply div_le_div_of_nonneg_right _ (by linarith)
        exact mul_le_mul_of_nonneg_left hbpow hh.le
    _ = (1 + 1 / (k : ℝ)) ^ k / (2 * Real.exp 1) := by rw [hPk]; field_simp
    _ < Real.exp 1 / (2 * Real.exp 1) := by
        apply div_lt_div_of_pos_right he (by positivity)
    _ = 1 / 2 := by field_simp

/-- A term `q < p` of the first sum. -/
lemma A2_bound {k k' ks : ℕ} (hks : 4 ≤ ks) (hk' : ks ≤ k') (hkk : k' < k) {h_ bp bq M pm x : ℝ}
    (hh : 0 < h_) (hbp0 : 0 ≤ bp) (hbp1 : bp ≤ 1 / 2) (hpm : 0 < pm) (hbq : pm < bq) (hbq1 : bq ≤ 1)
    (hPk : h_ * bq ^ (k' ^ 2 - 1) = qk k' / (2 * Real.exp 1)) (hM : (k' : ℝ) + 1 ≤ M) (hx : 0 ≤ x) :
    ((k : ℝ) + 1) * (bp ^ k * ((1 + 1 / (k' : ℝ)) ^ k *
      (h_ * (bq ^ ((k' - 1) * k - 1) - x) / (((((k' - 1) * k : ℕ) : ℝ) - 1) * M)))) ≤
      (1 / 2) ^ (ks + 1) * betaK ks ^ (k - k') / pm := by
  have hk2 : 2 ≤ k' := by omega
  have hq := qk_pos hk2
  have hE : 0 < Real.exp 1 := Real.exp_pos 1
  have hbq0 : 0 < bq := lt_trans hpm hbq
  set d := k - k' with hd
  have hkd : k = k' + d := by omega
  -- exponents
  have hηge : k' ^ 2 - 1 ≤ (k' - 1) * k := by
    have : (k' - 1) * (k' + 1) = k' ^ 2 - 1 := by
      cases k' with
      | zero => omega
      | succ j => simp [sq]; ring_nf; omega
    rw [← this]; exact Nat.mul_le_mul_left _ (by omega)
  have he : k' ^ 2 - 2 ≤ (k' - 1) * k - 1 := by omega
  have hden : qk k' ≤ ((((k' - 1) * k : ℕ) : ℝ) - 1) := by
    have h1 : ((k' ^ 2 - 1 : ℕ) : ℝ) ≤ (((k' - 1) * k : ℕ) : ℝ) := by exact_mod_cast hηge
    have h2 : ((k' ^ 2 - 1 : ℕ) : ℝ) = (k' : ℝ) ^ 2 - 1 := by
      rw [Nat.cast_sub (by nlinarith)]; push_cast; ring
    unfold qk; have : (1 : ℝ) ≤ k' := by exact_mod_cast (show 1 ≤ k' by omega)
    linarith
  have hbe : bq ^ ((k' - 1) * k - 1) ≤ bq ^ (k' ^ 2 - 2) := pow_le_pow_of_le_one hbq0.le hbq1 he
  have hPk2 : h_ * bq ^ (k' ^ 2 - 2) = qk k' / (2 * Real.exp 1 * bq) := by
    have : bq ^ (k' ^ 2 - 1) = bq ^ (k' ^ 2 - 2) * bq := by
      rw [← pow_succ]; congr 1
      have : 4 ≤ k' ^ 2 := by nlinarith
      omega
    rw [this] at hPk
    have h3 : qk k' = h_ * (bq ^ (k' ^ 2 - 2) * bq) * (2 * Real.exp 1) := by
      rw [hPk]; field_simp
    rw [h3]; field_simp
  -- the inner fraction is at most `1/(2 e pm (k'+1))`
  have hinner : h_ * (bq ^ ((k' - 1) * k - 1) - x) / (((((k' - 1) * k : ℕ) : ℝ) - 1) * M) ≤
      1 / (2 * Real.exp 1 * pm * ((k' : ℝ) + 1)) := by
    have hnum : h_ * (bq ^ ((k' - 1) * k - 1) - x) ≤ qk k' / (2 * Real.exp 1 * pm) := by
      calc h_ * (bq ^ ((k' - 1) * k - 1) - x) ≤ h_ * bq ^ (k' ^ 2 - 2) := by
            apply mul_le_mul_of_nonneg_left _ hh.le; linarith
        _ = qk k' / (2 * Real.exp 1 * bq) := hPk2
        _ ≤ qk k' / (2 * Real.exp 1 * pm) := by
            apply div_le_div_of_nonneg_left (by linarith) (by positivity)
            exact mul_le_mul_of_nonneg_left hbq.le (by positivity)
    have hk'0 : (0 : ℝ) < (k' : ℝ) + 1 := by positivity
    calc _ ≤ (qk k' / (2 * Real.exp 1 * pm)) / (qk k' * ((k' : ℝ) + 1)) :=
          div_le_div₀ (by positivity) hnum (by positivity)
            (mul_le_mul hden hM hk'0.le (by linarith))
      _ = 1 / (2 * Real.exp 1 * pm * ((k' : ℝ) + 1)) := by field_simp
  have hc0 : 0 ≤ (1 + 1 / (k' : ℝ)) ^ k := by positivity
  have hB0 : 0 ≤ 1 / (2 * Real.exp 1 * pm * ((k' : ℝ) + 1)) := by positivity
  have hbpk : bp ^ k ≤ (1 / 2) ^ k := pow_le_pow_left₀ hbp0 hbp1 k
  -- `(1 + 1/k')^k ≤ e (1 + 1/k')^d` and `(k+1)/(k'+1) ≤ (1 + 1/(k'+1))^d`
  have hcE : (1 + 1 / (k' : ℝ)) ^ k ≤ Real.exp 1 * (1 + 1 / (k' : ℝ)) ^ d := by
    rw [hkd, pow_add]
    exact mul_le_mul_of_nonneg_right (one_add_inv_pow_lt_e (by omega)).le (by positivity)
  have hbern := bern_ratio k' d
  have hratio : ((k : ℝ) + 1) / ((k' : ℝ) + 1) ≤ (1 + 1 / ((k' : ℝ) + 1)) ^ d := by
    have : ((k' + 1 + d : ℕ) : ℝ) = (k : ℝ) + 1 := by rw [hkd]; push_cast; ring
    rw [this] at hbern; push_cast at hbern; exact hbern
  have hk'0 : (0 : ℝ) < (k' : ℝ) + 1 := by positivity
  calc ((k : ℝ) + 1) * (bp ^ k * ((1 + 1 / (k' : ℝ)) ^ k *
        (h_ * (bq ^ ((k' - 1) * k - 1) - x) / (((((k' - 1) * k : ℕ) : ℝ) - 1) * M))))
      ≤ ((k : ℝ) + 1) * (bp ^ k * ((1 + 1 / (k' : ℝ)) ^ k *
          (1 / (2 * Real.exp 1 * pm * ((k' : ℝ) + 1))))) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        apply mul_le_mul_of_nonneg_left _ (pow_nonneg hbp0 k)
        exact mul_le_mul_of_nonneg_left hinner hc0
    _ ≤ ((k : ℝ) + 1) * ((1 / 2) ^ k * (Real.exp 1 * (1 + 1 / (k' : ℝ)) ^ d *
          (1 / (2 * Real.exp 1 * pm * ((k' : ℝ) + 1))))) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact mul_le_mul hbpk (mul_le_mul_of_nonneg_right hcE hB0) (by positivity) (by positivity)
    _ = (1 / 2) ^ (k + 1) * (1 + 1 / (k' : ℝ)) ^ d * (((k : ℝ) + 1) / ((k' : ℝ) + 1)) / pm := by
        rw [pow_succ]; field_simp
    _ ≤ (1 / 2) ^ (k + 1) * (1 + 1 / (k' : ℝ)) ^ d * (1 + 1 / ((k' : ℝ) + 1)) ^ d / pm := by
        apply div_le_div_of_nonneg_right _ hpm.le
        exact mul_le_mul_of_nonneg_left hratio (by positivity)
    _ = (1 / 2) ^ (k' + 1) * betaK k' ^ d / pm := by
        unfold betaK
        rw [hkd, show k' + d + 1 = (k' + 1) + d by ring, pow_add]
        rw [show ((1 + 1 / (k' : ℝ)) * (1 + 1 / ((k' : ℝ) + 1)) / 2) ^ d =
          (1 / 2) ^ d * (1 + 1 / (k' : ℝ)) ^ d * (1 + 1 / ((k' : ℝ) + 1)) ^ d by
          rw [div_pow, mul_pow]; simp only [one_div, inv_pow]; ring]
        ring
    _ ≤ (1 / 2) ^ (ks + 1) * betaK ks ^ d / pm := by
        apply div_le_div_of_nonneg_right _ hpm.le
        apply mul_le_mul (pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega))
          (pow_le_pow_left₀ (betaK_nonneg k') (betaK_anti (by omega) hk') d)
          (pow_nonneg (betaK_nonneg k') d) (by positivity)

/-- A term `q < p` of the second sum. -/
lemma A3_bound {k k' ks : ℕ} (hks : 4 ≤ ks) (hk' : ks ≤ k') {bp bq : ℝ}
    (hbp0 : 0 ≤ bp) (hbp1 : bp ≤ 1 / 2) (hbq0 : 0 ≤ bq) (hbq1 : bq ≤ 1 / 2) :
    ((k : ℝ) + 1) * (bp ^ k * ((1 + 1 / (k' : ℝ)) ^ k * bq ^ ((k' - 1) * k))) ≤
      ((k : ℝ) + 1) * ((1 / √2) ^ k * (1 / 2) ^ ((ks - 1) * k)) := by
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have hs2 : (1 + 1 / (k' : ℝ)) ≤ √2 := by
    have h4 : (4 : ℝ) ≤ k' := by exact_mod_cast (show 4 ≤ k' by omega)
    have h1 : 1 / (k' : ℝ) ≤ 1 / 4 := one_div_le_one_div_of_le (by norm_num) h4
    have h2 : (5 / 4 : ℝ) ≤ √2 := by
      rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
    linarith
  have hc : (1 + 1 / (k' : ℝ)) ^ k ≤ √2 ^ k := pow_le_pow_left₀ (by positivity) hs2 k
  have hbpk : bp ^ k ≤ (1 / 2) ^ k := pow_le_pow_left₀ hbp0 hbp1 k
  have hbqk : bq ^ ((k' - 1) * k) ≤ (1 / 2) ^ ((ks - 1) * k) := by
    calc bq ^ ((k' - 1) * k) ≤ (1 / 2) ^ ((k' - 1) * k) := pow_le_pow_left₀ hbq0 hbq1 _
      _ ≤ (1 / 2) ^ ((ks - 1) * k) := pow_le_pow_of_le_one (by norm_num) (by norm_num)
          (Nat.mul_le_mul_right _ (by omega))
  calc bp ^ k * ((1 + 1 / (k' : ℝ)) ^ k * bq ^ ((k' - 1) * k))
      ≤ (1 / 2) ^ k * (√2 ^ k * (1 / 2) ^ ((ks - 1) * k)) :=
        mul_le_mul hbpk (mul_le_mul hc hbqk (by positivity) (by positivity)) (by positivity)
          (by positivity)
    _ = (1 / √2) ^ k * (1 / 2) ^ ((ks - 1) * k) := by
        rw [← mul_assoc, ← mul_pow]
        congr 2
        have : (0 : ℝ) < √2 := by positivity
        have h2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
        field_simp
        rw [h2]

/-- `g(k) = (k+1)² (1/√2)^k (1/2)^{(k*-1)k}` is non-increasing. -/
lemma g_anti {ks : ℕ} (hks : 4 ≤ ks) {k : ℕ} (hk : 1 ≤ k) :
    ((k : ℝ) + 2) ^ 2 * ((1 / √2) ^ (k + 1) * (1 / 2) ^ ((ks - 1) * (k + 1))) ≤
      ((k : ℝ) + 1) ^ 2 * ((1 / √2) ^ k * (1 / 2) ^ ((ks - 1) * k)) := by
  have hs : (0 : ℝ) < 1 / √2 := by positivity
  have hs1 : 1 / √2 ≤ (1 : ℝ) := by
    rw [div_le_one (by positivity)]; exact Real.one_le_sqrt.mpr (by norm_num)
  have e1 : (1 / 2 : ℝ) ^ ((ks - 1) * (k + 1)) = (1 / 2) ^ ((ks - 1) * k) * (1 / 2) ^ (ks - 1) := by
    rw [← pow_add]; congr 1
  have e2 : (1 / 2 : ℝ) ^ (ks - 1) ≤ 1 / 8 := by
    calc (1 / 2 : ℝ) ^ (ks - 1) ≤ (1 / 2) ^ 3 := pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
      _ = 1 / 8 := by norm_num
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have e3 : ((k : ℝ) + 2) ^ 2 ≤ 4 * ((k : ℝ) + 1) ^ 2 := by nlinarith
  rw [e1, pow_succ]
  have hA : 0 ≤ (1 / √2 : ℝ) ^ k * (1 / 2) ^ ((ks - 1) * k) := by positivity
  have hp : 0 ≤ (1 / 2 : ℝ) ^ (ks - 1) := by positivity
  calc ((k : ℝ) + 2) ^ 2 * ((1 / √2) ^ k * (1 / √2) * ((1 / 2) ^ ((ks - 1) * k) * (1 / 2) ^ (ks - 1)))
      = (((k : ℝ) + 2) ^ 2 * ((1 / √2) * (1 / 2) ^ (ks - 1))) *
          ((1 / √2) ^ k * (1 / 2) ^ ((ks - 1) * k)) := by ring
    _ ≤ (((k : ℝ) + 1) ^ 2) * ((1 / √2) ^ k * (1 / 2) ^ ((ks - 1) * k)) := by
        apply mul_le_mul_of_nonneg_right _ hA
        have : (1 / √2) * (1 / 2 : ℝ) ^ (ks - 1) ≤ 1 / 8 := by
          calc (1 / √2) * (1 / 2 : ℝ) ^ (ks - 1) ≤ 1 * (1 / 8) := mul_le_mul hs1 e2 hp (by norm_num)
            _ = 1 / 8 := by ring
        nlinarith

lemma g_le {ks : ℕ} (hks : 4 ≤ ks) : ∀ k, ks + 1 ≤ k →
    ((k : ℝ) + 1) ^ 2 * ((1 / √2) ^ k * (1 / 2) ^ ((ks - 1) * k)) ≤
      ((ks : ℝ) + 2) ^ 2 * ((1 / √2) ^ (ks + 1) * (1 / 2) ^ ((ks - 1) * (ks + 1))) := by
  intro k hk
  induction k with
  | zero => omega
  | succ k ih =>
    rcases Nat.lt_or_ge (ks + 1) (k + 1) with h' | h'
    · have := g_anti hks (k := k) (by omega)
      have ih' := ih (by omega)
      push_cast
      linarith
    · have : k + 1 = ks + 1 := by omega
      rw [this]; push_cast; ring_nf; exact le_rfl

/-- **The condition on `A_p`** for the canonical threshold data. -/
theorem canon_A {V R : ℤ} (h : CanonHyp V R) (pm : ℝ) (ks : ℕ) (hpm : 0 < pm) (hpmlo : pm ≤ piLo V R)
    (hks : 4 ≤ ks) (hkf : ks ≤ kfC V R)
    (H6 : (1 / 2 : ℝ) ^ (ks + 1) * betaK ks / ((1 - betaK ks) * pm) +
      ((ks : ℝ) + 2) ^ 2 * ((1 / √2) ^ (ks + 1) * (1 / 2) ^ ((ks - 1) * (ks + 1))) ≤ 1 / 2) :
    ∀ p, 1 ≤ p → p ≤ PC V R → AT V R (κC V R) (bC V R) p < 1 / ((κC V R p : ℝ) + 1) := by
  intro p hp1 hpP
  have htd := canon_isThreshold h
  obtain ⟨hf2, hf, hfmin⟩ := kfC_spec h
  obtain ⟨hl2, hl, hlmin⟩ := klC_spec h
  have hfl := kfC_le_klC h
  have hh : 0 < hT V R := by linarith [h.hh]
  have hPdef : PC V R = klC V R - kfC V R + 1 := rfl
  have hκ : ∀ q, κC V R q = kfC V R + q - 1 := fun q => rfl
  set k := κC V R p with hkdef
  have hk : k = kfC V R + p - 1 := rfl
  have hbpos : ∀ q, q ≤ PC V R → 0 < bC V R q := fun q hq => b_pos h.hR h.hVR htd hq
  have hbhalf : ∀ q, q ≤ PC V R → bC V R q < 1 / 2 := by
    intro q hq
    have := b_mono htd hq le_rfl
    rw [htd.hbP] at this
    linarith [h.piHi_lt_half]
  have hbp : bC V R p ≤ PiK V R k := by
    unfold bC
    rw [if_neg (by omega)]
    split_ifs with hpP'
    · exact le_rfl
    · have : k = klC V R := by rw [hk]; unfold PC at hpP; omega
      rw [this]; exact hl
  have hbq : ∀ q, 1 ≤ q → q < p → bC V R q = PiK V R (κC V R q) ∧ pm < bC V R q := by
    intro q hq1 hqp
    refine ⟨by unfold bC; rw [if_neg (by omega), if_pos (by omega)], ?_⟩
    have := htd.hb 0 (by omega)
    have h2 := b_mono htd (show 1 ≤ q by omega) (by omega)
    rw [htd.hb0] at this
    linarith
  have hMT : ∀ q, ((κC V R q : ℕ) : ℝ) + 1 ≤ MT (κC V R) (bC V R) q := by
    intro q; unfold MT; push_cast; have : (0 : ℝ) ≤ ⌊(κC V R q : ℝ) * bC V R (q - 1)⌋₊ := by positivity
    linarith
  have hβ0 := betaK_nonneg ks
  have hβ1 := betaK_lt_one hks
  -- the three kinds of terms
  set T1 : ℕ → ℝ := fun q => (1 + 1 / (κC V R q : ℝ)) ^ κC V R p *
      (hT V R * (bC V R q ^ (etaT (κC V R) q p - 1) - bC V R (q - 1) ^ (etaT (κC V R) q p - 1)) /
        ((((etaT (κC V R) q p : ℕ) : ℝ) - 1) * MT (κC V R) (bC V R) q)) with hT1
  set T2 : ℕ → ℝ := fun q => (1 + 1 / (κC V R q : ℝ)) ^ κC V R p * bC V R q ^ etaT (κC V R) q p with hT2
  have hA1 : ((k : ℝ) + 1) * (bC V R p ^ k * T1 p) < 1 / 2 := by
    simp only [hT1, etaT]
    exact A1_bound (show 2 ≤ k by omega) hh (hbpos p hpP).le hbp (hT_PiK_pow hh (by omega)) (hMT p)
      (pow_nonneg (hbpos (p - 1) (by omega)).le _)
  have hA2 : ∀ q ∈ Ico 1 p, ((k : ℝ) + 1) * (bC V R p ^ k * T1 q) ≤
      (1 / 2) ^ (ks + 1) * betaK ks ^ (p - q) / pm := by
    intro q hq
    rw [mem_Ico] at hq
    obtain ⟨hbqe, hbqpm⟩ := hbq q hq.1 hq.2
    have hdq : k - κC V R q = p - q := by rw [hk, hκ q]; omega
    rw [← hdq]
    simp only [hT1, etaT]
    exact A2_bound hks (by rw [hκ q]; omega) (by rw [hk, hκ q]; omega) hh (hbpos p hpP).le
      (hbhalf p hpP).le hpm hbqpm (by linarith [hbhalf q (by omega)])
      (by rw [hbqe]; exact hT_PiK_pow hh (by rw [hκ q]; omega)) (hMT q)
      (pow_nonneg (hbpos (q - 1) (by omega)).le _)
  have hA3 : ∀ q ∈ Ico 1 p, ((k : ℝ) + 1) * (bC V R p ^ k * T2 q) ≤
      ((k : ℝ) + 1) * ((1 / √2) ^ k * (1 / 2) ^ ((ks - 1) * k)) := by
    intro q hq
    rw [mem_Ico] at hq
    simp only [hT2, etaT]
    exact A3_bound hks (by rw [hκ q]; omega) (hbpos p hpP).le (hbhalf p hpP).le
      (hbpos q (by omega)).le (hbhalf q (by omega)).le
  -- sum up
  have hsplit : AT V R (κC V R) (bC V R) p = bC V R p ^ k * (T1 p + ∑ q ∈ Ico 1 p, T1 q +
      ∑ q ∈ Ico 1 p, T2 q) := by
    unfold AT
    have hI : Icc 1 p = Ico 1 (p + 1) := by ext q; simp
    rw [hI, sum_Ico_succ_top (by omega)]
    ring
  have hS1 : ((k : ℝ) + 1) * (bC V R p ^ k * ∑ q ∈ Ico 1 p, T1 q) ≤
      (1 / 2) ^ (ks + 1) * betaK ks / ((1 - betaK ks) * pm) := by
    rw [mul_sum, mul_sum]
    calc ∑ q ∈ Ico 1 p, ((k : ℝ) + 1) * (bC V R p ^ k * T1 q)
        ≤ ∑ q ∈ Ico 1 p, (1 / 2) ^ (ks + 1) * betaK ks ^ (p - q) / pm := sum_le_sum hA2
      _ = (1 / 2) ^ (ks + 1) / pm * ∑ q ∈ Ico 1 p, betaK ks ^ (p - q) := by
          rw [mul_sum]; apply sum_congr rfl; intro q _; ring
      _ ≤ (1 / 2) ^ (ks + 1) / pm * (betaK ks / (1 - betaK ks)) :=
          mul_le_mul_of_nonneg_left (geom_Ico_le hβ0 hβ1 p) (by positivity)
      _ = _ := by field_simp
  have hS2 : ((k : ℝ) + 1) * (bC V R p ^ k * ∑ q ∈ Ico 1 p, T2 q) ≤
      ((ks : ℝ) + 2) ^ 2 * ((1 / √2) ^ (ks + 1) * (1 / 2) ^ ((ks - 1) * (ks + 1))) := by
    rw [mul_sum, mul_sum]
    have hg0 : 0 ≤ ((ks : ℝ) + 2) ^ 2 * ((1 / √2) ^ (ks + 1) * (1 / 2) ^ ((ks - 1) * (ks + 1))) := by
      positivity
    by_cases hp1' : p = 1
    · subst hp1'; rw [Finset.Ico_self, sum_empty]; exact hg0
    calc ∑ q ∈ Ico 1 p, ((k : ℝ) + 1) * (bC V R p ^ k * T2 q)
        ≤ ∑ q ∈ Ico 1 p, ((k : ℝ) + 1) * ((1 / √2) ^ k * (1 / 2) ^ ((ks - 1) * k)) := sum_le_sum hA3
      _ = ((p - 1 : ℕ) : ℝ) * (((k : ℝ) + 1) * ((1 / √2) ^ k * (1 / 2) ^ ((ks - 1) * k))) := by
          rw [sum_const, Nat.card_Ico, nsmul_eq_mul]
      _ ≤ ((k : ℝ) + 1) * (((k : ℝ) + 1) * ((1 / √2) ^ k * (1 / 2) ^ ((ks - 1) * k))) := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          have : p - 1 ≤ k + 1 := by omega
          exact_mod_cast (show ((p - 1 : ℕ) : ℝ) ≤ ((k + 1 : ℕ) : ℝ) by exact_mod_cast this)
      _ = ((k : ℝ) + 1) ^ 2 * ((1 / √2) ^ k * (1 / 2) ^ ((ks - 1) * k)) := by ring
      _ ≤ _ := g_le hks k (by omega)
  have htot : ((k : ℝ) + 1) * AT V R (κC V R) (bC V R) p < 1 := by
    rw [hsplit]
    have e : ((k : ℝ) + 1) * (bC V R p ^ k * (T1 p + ∑ q ∈ Ico 1 p, T1 q + ∑ q ∈ Ico 1 p, T2 q)) =
        ((k : ℝ) + 1) * (bC V R p ^ k * T1 p) + ((k : ℝ) + 1) * (bC V R p ^ k * ∑ q ∈ Ico 1 p, T1 q) +
          ((k : ℝ) + 1) * (bC V R p ^ k * ∑ q ∈ Ico 1 p, T2 q) := by ring
    rw [e]
    linarith
  rw [lt_div_iff₀ (by positivity)]
  linarith

end KtMinor45
