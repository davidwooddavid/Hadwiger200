import HadwigerConstant.WoodExtremal.Vendor.Riemann13

/-!
# The numerical facts (H3)–(H6) of Lemma 13

The constants (rational numbers chosen with the script `scripts/riem13.py`; everything is
checked here): for `j = 1, 2, 3`,
`α_j = 0.070735, 0.156821, 0.292483`, `p_j^- = 0.158431, 0.235948, 0.300301`,
`p_j^+ = 0.158433, 0.235949, 0.300302`, `k*_j = 7, 8, 9`, and lower bounds
`Γ_j ≥ 3.209728, 1.457932, 0.791311` (Riemann sums with 1000 steps).
-/

set_option linter.unusedVariables false

namespace KtMinor45

open Real

/-- `β` as a rational. -/
def betaQ (k : ℕ) : ℚ := (1 + 1 / (k : ℚ)) * (1 + 1 / ((k : ℚ) + 1)) / 2

lemma betaQ_eq (k : ℕ) : ((betaQ k : ℚ) : ℝ) = betaK k := by
  unfold betaQ betaK; push_cast; ring

def h3chk (α : ℚ) : Bool := decide (1 ≤ 9 / 2 * α * (8944 / 1000)) && decide (1 < 9 * (2718 / 1000) * α)

def h4chk (α gl : ℚ) : Bool :=
  decide (1 + ((1 / 2) * logHi 80 + logHi 9 + 1 - logLo (1 / α)) / 80 < (9 / 2 * α * gl) ^ 2)

def h5chk (pm : ℚ) (ks : ℕ) : Bool :=
  decide ((((ks : ℚ) - 1) ^ 2 - 1) * logHi (1 / pm) + logHi (((ks : ℚ) - 1) ^ 2 - ks) ≤ 80)

def h6chk (pm : ℚ) (ks : ℕ) : Bool :=
  decide ((1 / 2 : ℚ) ^ (ks + 1) * betaQ ks / ((1 - betaQ ks) * pm) +
    ((ks : ℚ) + 2) ^ 2 * ((70711 / 100000) ^ (ks + 1) * (1 / 2) ^ ((ks - 1) * (ks + 1))) ≤ 1 / 2)

/-- `Γ(p⁺) ≥ gl` via the Riemann sum. -/
def gamchk (pp gl : ℚ) : Bool := decide (gl ≤ riem pp ((4999 / 10000 - pp) / 1000) 1000)

lemma sqrt80_ge : (8944 / 1000 : ℝ) ≤ √80 := by
  rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num

lemma e_ge : (2718 / 1000 : ℝ) ≤ Real.exp 1 := by
  have := Real.exp_one_gt_d9; linarith

lemma H3_of (α : ℚ) (h : h3chk α = true) :
    1 ≤ 4.5 * (α : ℝ) * √80 ∧ 1 < 9 * Real.exp 1 * (α : ℝ) := by
  unfold h3chk at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨h1, h2⟩ := h
  have h1' : ((1 : ℚ) : ℝ) ≤ ((9 / 2 * α * (8944 / 1000) : ℚ) : ℝ) := by exact_mod_cast h1
  have h2' : ((1 : ℚ) : ℝ) < ((9 * (2718 / 1000) * α : ℚ) : ℝ) := by exact_mod_cast h2
  push_cast at h1' h2'
  have hα : (0 : ℝ) < α := by nlinarith
  constructor
  · have := sqrt80_ge; nlinarith
  · have := e_ge; nlinarith

lemma H4_of (α gl : ℚ) (hα : 0 < α) (hα1 : α < 1) (hgl : 0 < gl) (h : h4chk α gl = true) :
    √(1 + ((1 / 2) * Real.log 80 + Real.log (9 * Real.exp 1 * α)) / 80) < 4.5 * (α : ℝ) * gl := by
  unfold h4chk at h
  rw [decide_eq_true_eq] at h
  have h' : ((1 + ((1 / 2) * logHi 80 + logHi 9 + 1 - logLo (1 / α)) / 80 : ℚ) : ℝ) <
      (((9 / 2 * α * gl) ^ 2 : ℚ) : ℝ) := by exact_mod_cast h
  push_cast at h'
  have l80 := (log_sound (80 : ℚ) (by norm_num)).2
  have l9 := (log_sound (9 : ℚ) (by norm_num)).2
  have la := (log_sound (1 / α) (by rw [le_div_iff₀ hα]; linarith)).1
  push_cast at l80 l9 la
  have hα' : (0 : ℝ) < α := by exact_mod_cast hα
  have hlog : Real.log (9 * Real.exp 1 * α) = Real.log 9 + 1 - Real.log (1 / α) := by
    rw [Real.log_mul (by positivity) hα'.ne', Real.log_mul (by norm_num) (Real.exp_pos 1).ne',
      Real.log_exp, one_div, Real.log_inv]; ring
  rw [hlog]
  have hgl' : (0 : ℝ) < gl := by exact_mod_cast hgl
  rw [Real.sqrt_lt' (by positivity)]
  have : (1 + ((1 / 2) * Real.log 80 + (Real.log 9 + 1 - Real.log (1 / α))) / 80 : ℝ) ≤
      1 + ((1 / 2) * ((logHi 80 : ℚ) : ℝ) + ((logHi 9 : ℚ) : ℝ) + 1 - ((logLo (1 / α) : ℚ) : ℝ)) / 80 := by
    have : (1 / 2) * Real.log 80 + (Real.log 9 + 1 - Real.log (1 / α)) ≤
        (1 / 2) * ((logHi 80 : ℚ) : ℝ) + ((logHi 9 : ℚ) : ℝ) + 1 - ((logLo (1 / α) : ℚ) : ℝ) := by
      push_cast; linarith
    linarith
  push_cast at this
  nlinarith

lemma H5_of (pm : ℚ) (ks : ℕ) (hpm : 0 < pm) (hpm1 : pm ≤ 1) (hks : 3 ≤ ks) (h : h5chk pm ks = true) :
    (((ks : ℝ) - 1) ^ 2 - 1) * Real.log (1 / pm) + Real.log (((ks : ℝ) - 1) ^ 2 - ks) ≤ 80 := by
  unfold h5chk at h
  rw [decide_eq_true_eq] at h
  have h' : (((((ks : ℚ) - 1) ^ 2 - 1) * logHi (1 / pm) + logHi (((ks : ℚ) - 1) ^ 2 - ks) : ℚ) : ℝ) ≤
      ((80 : ℚ) : ℝ) := by exact_mod_cast h
  push_cast at h'
  have hk : (3 : ℚ) ≤ ks := by exact_mod_cast hks
  have l1 := (log_sound (1 / pm) (by rw [le_div_iff₀ hpm]; linarith)).2
  have l2 := (log_sound (((ks : ℚ) - 1) ^ 2 - ks) (by nlinarith)).2
  push_cast at l1 l2
  have hk' : (3 : ℝ) ≤ ks := by exact_mod_cast hks
  have hn : (0 : ℝ) ≤ ((ks : ℝ) - 1) ^ 2 - 1 := by nlinarith
  have := mul_le_mul_of_nonneg_left l1 hn
  linarith

lemma H6_of (pm : ℚ) (ks : ℕ) (hpm : 0 < pm) (hks : 4 ≤ ks) (h : h6chk pm ks = true) :
    (1 / 2 : ℝ) ^ (ks + 1) * betaK ks / ((1 - betaK ks) * pm) +
      ((ks : ℝ) + 2) ^ 2 * ((1 / √2) ^ (ks + 1) * (1 / 2) ^ ((ks - 1) * (ks + 1))) ≤ 1 / 2 := by
  unfold h6chk at h
  rw [decide_eq_true_eq] at h
  have h' : (((1 / 2 : ℚ) ^ (ks + 1) * betaQ ks / ((1 - betaQ ks) * pm) +
      ((ks : ℚ) + 2) ^ 2 * ((70711 / 100000) ^ (ks + 1) * (1 / 2) ^ ((ks - 1) * (ks + 1))) : ℚ) : ℝ) ≤
      ((1 / 2 : ℚ) : ℝ) := by exact_mod_cast h
  push_cast at h'
  rw [betaQ_eq] at h'
  have hs : 1 / √2 ≤ (70711 / 100000 : ℝ) := by
    rw [div_le_iff₀ (by positivity)]
    have : (100000 / 70711 : ℝ) ≤ √2 := by
      rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
    have h2 : (1 : ℝ) = 70711 / 100000 * (100000 / 70711) := by norm_num
    nlinarith
  have hp : (1 / √2 : ℝ) ^ (ks + 1) ≤ (70711 / 100000) ^ (ks + 1) :=
    pow_le_pow_left₀ (by positivity) hs _
  have : ((ks : ℝ) + 2) ^ 2 * ((1 / √2) ^ (ks + 1) * (1 / 2) ^ ((ks - 1) * (ks + 1))) ≤
      ((ks : ℝ) + 2) ^ 2 * ((70711 / 100000) ^ (ks + 1) * (1 / 2) ^ ((ks - 1) * (ks + 1))) := by
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact mul_le_mul_of_nonneg_right hp (by positivity)
  linarith

lemma Gam_of (pp gl : ℚ) (hpp : 0 < pp) (hpp1 : pp < 4999 / 10000) (h : gamchk pp gl = true) :
    (gl : ℝ) ≤ GamI pp := by
  unfold gamchk at h
  rw [decide_eq_true_eq] at h
  have hΔ : (0 : ℚ) ≤ (4999 / 10000 - pp) / 1000 := by linarith
  have hend : (pp : ℝ) + ((1000 : ℕ) : ℝ) * (((4999 / 10000 - pp) / 1000 : ℚ) : ℝ) = 4999 / 10000 := by
    push_cast; ring
  have hint := integral_ge_riem hpp hΔ 1000 (by rw [hend]; norm_num)
  rw [hend] at hint
  have h' : ((gl : ℚ) : ℝ) ≤ ((riem pp ((4999 / 10000 - pp) / 1000) 1000 : ℚ) : ℝ) := by exact_mod_cast h
  unfold GamI
  linarith

/-! ## The checks for `j = 1, 2, 3` -/

theorem chk13_1 : h3chk (70735 / 1000000) = true ∧ h4chk (70735 / 1000000) (3209728 / 1000000) = true ∧
    h5chk (158431 / 1000000) 7 = true ∧ h6chk (158431 / 1000000) 7 = true ∧
    gamchk (158433 / 1000000) (3209728 / 1000000) = true := by decide +kernel

theorem chk13_2 : h3chk (156821 / 1000000) = true ∧ h4chk (156821 / 1000000) (1457932 / 1000000) = true ∧
    h5chk (235948 / 1000000) 8 = true ∧ h6chk (235948 / 1000000) 8 = true ∧
    gamchk (235949 / 1000000) (1457932 / 1000000) = true := by decide +kernel

theorem chk13_3 : h3chk (292483 / 1000000) = true ∧ h4chk (292483 / 1000000) (791311 / 1000000) = true ∧
    h5chk (300301 / 1000000) 9 = true ∧ h6chk (300301 / 1000000) 9 = true ∧
    gamchk (300302 / 1000000) (791311 / 1000000) = true := by decide +kernel

end KtMinor45
