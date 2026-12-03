import HadwigerConstant.WoodExtremal.Vendor.Numbers13
import HadwigerConstant.WoodExtremal.Vendor.Slopes
import HadwigerConstant.WoodExtremal.Vendor.Red1
import HadwigerConstant.WoodExtremal.Vendor.Threshold

/-!
# Lemma 13 (the range `log t ≥ 80`)
-/

set_option linter.unusedVariables false

namespace KtMinor45

open Real

universe u

/-- `y ↦ y/√(log(2ey))` is non-decreasing for `y ≥ 1`. -/
lemma ratio_mono {y1 y2 : ℝ} (h1 : 1 ≤ y1) (h12 : y1 ≤ y2) :
    y1 / √(Real.log (2 * Real.exp 1 * y1)) ≤ y2 / √(Real.log (2 * Real.exp 1 * y2)) := by
  have hE := Real.exp_pos 1
  have hL1 : 1 ≤ Real.log (2 * Real.exp 1 * y1) := by
    rw [Real.log_mul (by positivity) (by linarith), Real.log_mul (by norm_num) hE.ne', Real.log_exp]
    have := Real.log_nonneg h1
    have : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    linarith
  have hy2 : 0 < y2 := by linarith
  have hsplit : Real.log (2 * Real.exp 1 * y2) = Real.log (2 * Real.exp 1 * y1) + Real.log (y2 / y1) := by
    rw [← Real.log_mul (by positivity) (by positivity)]; congr 1; field_simp
  have hlr : Real.log (y2 / y1) ≤ y2 / y1 - 1 := by
    have := Real.add_one_le_exp (Real.log (y2 / y1))
    rw [Real.exp_log (by positivity)] at this; linarith
  set L1 := Real.log (2 * Real.exp 1 * y1)
  set L2 := Real.log (2 * Real.exp 1 * y2)
  have hL2 : 1 ≤ L2 := by
    have : 0 ≤ Real.log (y2 / y1) := Real.log_nonneg (by rw [le_div_iff₀ (by linarith)]; linarith)
    linarith
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  -- `y1² L2 ≤ y2² L1`
  have key : y1 ^ 2 * L2 ≤ y2 ^ 2 * L1 := by
    have e1 : y1 ^ 2 * L2 ≤ y1 ^ 2 * L1 + y1 * (y2 - y1) := by
      rw [hsplit]
      have : y1 ^ 2 * Real.log (y2 / y1) ≤ y1 ^ 2 * (y2 / y1 - 1) :=
        mul_le_mul_of_nonneg_left hlr (by positivity)
      have e : y1 ^ 2 * (y2 / y1 - 1) = y1 * (y2 - y1) := by field_simp
      nlinarith
    have e2 : y1 * (y2 - y1) ≤ (y2 - y1) * (y2 + y1) * L1 := by
      have h3 : y1 ≤ (y2 + y1) * L1 := by nlinarith
      have h4 : 0 ≤ y2 - y1 := by linarith
      have := mul_le_mul_of_nonneg_left h3 h4
      linarith
    nlinarith
  have hs1 : √L1 * √L1 = L1 := Real.mul_self_sqrt (by linarith)
  have hs2 : √L2 * √L2 = L2 := Real.mul_self_sqrt (by linarith)
  have hsq1 : 0 ≤ √L1 := Real.sqrt_nonneg _
  have hsq2 : 0 ≤ √L2 := Real.sqrt_nonneg _
  -- `(y1 √L2)² ≤ (y2 √L1)²`
  have : (y1 * √L2) ^ 2 ≤ (y2 * √L1) ^ 2 := by
    rw [mul_pow, mul_pow, sq (√L2), sq (√L1), hs1, hs2]; exact key
  exact (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by norm_num : (2 : ℕ) ≠ 0)).mp this

/-- `λ ↦ (½ log λ + C)/λ` is non-increasing on `[80, ∞)` for `C > 0`. -/
lemma phiL_anti {C l : ℝ} (hC : 0 < C) (hl : 80 ≤ l) :
    ((1 / 2) * Real.log l + C) / l ≤ ((1 / 2) * Real.log 80 + C) / 80 := by
  have hlog : Real.log l - Real.log 80 ≤ l / 80 - 1 := by
    rw [← Real.log_div (by linarith) (by norm_num)]
    have := Real.add_one_le_exp (Real.log (l / 80))
    rw [Real.exp_log (by positivity)] at this; linarith
  have h80 : 1 < Real.log 80 := by
    rw [Real.lt_log_iff_exp_lt (by norm_num)]
    have := Real.exp_one_lt_d9; linarith
  rw [div_le_div_iff₀ (by linarith) (by norm_num)]
  nlinarith

/-- **The count**: from `h ≥ α c`, (H3) and (H4), `h Γ/√(log(2eh)) > t`. -/
theorem N_gt_t {t : ℕ} {α gl Γ hh : ℝ} (hlam : 80 ≤ Real.log t) (hα : 0 < α)
    (hh_ge : α * (4.5 * t * √(Real.log t)) ≤ hh)
    (H3a : 1 ≤ 4.5 * α * √80) (H3b : 1 < 9 * Real.exp 1 * α)
    (H4 : √(1 + ((1 / 2) * Real.log 80 + Real.log (9 * Real.exp 1 * α)) / 80) < 4.5 * α * gl)
    (hgl : gl ≤ Γ) (hgl0 : 0 < gl) :
    (t : ℝ) < hh * Γ / √(Real.log (2 * Real.exp 1 * hh)) := by
  set l := Real.log t with hl
  have ht1 : (1 : ℝ) ≤ t := by
    by_contra h0; push Not at h0
    have : Real.log t ≤ 0 := by
      rcases (Nat.cast_nonneg (α := ℝ) t).lt_or_eq with h1 | h1
      · exact Real.log_nonpos h1.le h0.le
      · rw [← h1]; simp
    linarith
  have hl0 : 0 < l := by linarith
  have hsl : √80 ≤ √l := Real.sqrt_le_sqrt hlam
  set c := 4.5 * (t : ℝ) * √l with hc
  have hac : 1 ≤ α * c := by
    have : (t : ℝ) ≤ α * c := by
      have h1 : 1 ≤ 4.5 * α * √l := le_trans H3a (by nlinarith)
      have : (t : ℝ) * 1 ≤ t * (4.5 * α * √l) := mul_le_mul_of_nonneg_left h1 (by linarith)
      rw [hc]; linarith
    linarith
  have hE := Real.exp_pos 1
  -- `h Γ/√(log 2eh) ≥ αc Γ/√(log 2eαc)`
  have hmono := ratio_mono hac hh_ge
  have hΓ0 : 0 < Γ := lt_of_lt_of_le hgl0 hgl
  have step1 : α * c * gl / √(Real.log (2 * Real.exp 1 * (α * c))) ≤ hh * Γ / √(Real.log (2 * Real.exp 1 * hh)) := by
    have := mul_le_mul_of_nonneg_left hmono hΓ0.le
    have e1 : α * c * gl / √(Real.log (2 * Real.exp 1 * (α * c))) ≤
        α * c * Γ / √(Real.log (2 * Real.exp 1 * (α * c))) :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hgl (by positivity)) (Real.sqrt_nonneg _)
    calc _ ≤ α * c * Γ / √(Real.log (2 * Real.exp 1 * (α * c))) := e1
      _ = Γ * (α * c / √(Real.log (2 * Real.exp 1 * (α * c)))) := by ring
      _ ≤ Γ * (hh / √(Real.log (2 * Real.exp 1 * hh))) := this
      _ = _ := by ring
  -- `log(2eαc) = λ (1 + (½ log λ + log 9eα)/λ)`
  have hsplit : Real.log (2 * Real.exp 1 * (α * c)) = l * (1 + ((1 / 2) * Real.log l + Real.log (9 * Real.exp 1 * α)) / l) := by
    have e : 2 * Real.exp 1 * (α * c) = (9 * Real.exp 1 * α) * (t * √l) := by rw [hc]; ring
    have ht0 : (t : ℝ) ≠ 0 := by positivity
    have hs0 : √l ≠ 0 := (Real.sqrt_pos.mpr hl0).ne'
    have h9 : 9 * Real.exp 1 * α ≠ 0 := by positivity
    rw [e, Real.log_mul h9 (mul_ne_zero ht0 hs0), Real.log_mul ht0 hs0, Real.log_sqrt hl0.le]
    field_simp
    ring
  have hC : 0 < Real.log (9 * Real.exp 1 * α) := Real.log_pos H3b
  have hφ := phiL_anti hC hlam
  set φ := ((1 / 2) * Real.log l + Real.log (9 * Real.exp 1 * α)) / l
  have hφ0 : 0 ≤ φ := by
    apply div_nonneg _ hl0.le
    have := Real.log_nonneg (show (1 : ℝ) ≤ l by linarith); linarith
  have hroot : √(Real.log (2 * Real.exp 1 * (α * c))) = √l * √(1 + φ) := by
    rw [hsplit, Real.sqrt_mul hl0.le]
  have hsq : √(1 + φ) ≤ √(1 + ((1 / 2) * Real.log 80 + Real.log (9 * Real.exp 1 * α)) / 80) :=
    Real.sqrt_le_sqrt (by linarith)
  have hsqpos : 0 < √(1 + φ) := Real.sqrt_pos.mpr (by linarith)
  have hslpos : 0 < √l := Real.sqrt_pos.mpr hl0
  have step2 : (t : ℝ) < α * c * gl / √(Real.log (2 * Real.exp 1 * (α * c))) := by
    rw [hroot, lt_div_iff₀ (by positivity), hc]
    have : √(1 + φ) < 4.5 * α * gl := lt_of_le_of_lt hsq H4
    have ht0 : (0 : ℝ) < t := by linarith
    have := mul_lt_mul_of_pos_left this (show 0 < (t : ℝ) * √l by positivity)
    nlinarith
  linarith

end KtMinor45

namespace KtMinor45

open Real

/-! ## The slope data and the bounds for `v_j`, `h`, `π_lo` -/

/-- `E = 10^{-15}`. -/
def E13 : ℚ := 1 / 10 ^ 15

def l1lo : ℚ := logLo ((485 / 1000) / (305 / 1000 + E13))
def l1hi : ℚ := logHi ((485 / 1000 + E13) / (305 / 1000))
def l2lo : ℚ := logLo ((903 / 1000) / (485 / 1000 + E13))
def l2hi : ℚ := logHi ((903 / 1000 + E13) / (485 / 1000))
def l3lo : ℚ := logLo (2 / (903 / 1000 + E13))
def l3hi : ℚ := logHi ((2 + E13) / (903 / 1000))

def X1lo : ℚ := 305 / 1000 * (1 + l1lo)
def X1hi : ℚ := (305 / 1000 + E13) * (1 + l1hi)
def X2lo : ℚ := X1lo + 351 / 1000 * l2lo
def X2hi : ℚ := X1hi + (351 / 1000 + E13) * l2hi
def X3lo : ℚ := X2lo + 389 / 1000 * l3lo
def X3hi : ℚ := X2hi + (389 / 1000 + E13) * l3hi

/-- The bounds for one level: `h ≥ α c`, `p⁻ ≤ π_lo ≤ p⁺`. -/
def levchk (ρ Xlo Xhi α pm pp : ℚ) : Bool :=
  decide (0 < α) && decide (α ≤ (Xlo - ρ - 3 * E13) / 2) && decide (0 < Xlo - E13) &&
    decide (pm ≤ ((Xlo - ρ - 3 * E13) / 2) / (Xhi + E13)) &&
    decide (((Xhi - ρ + E13) / 2) / (Xlo - E13) ≤ pp)

theorem chk13_lev : levchk (305 / 1000) X1lo X1hi (70735 / 1000000) (158431 / 1000000) (158433 / 1000000) = true ∧
    levchk (351 / 1000) X2lo X2hi (156821 / 1000000) (235948 / 1000000) (235949 / 1000000) = true ∧
    levchk (389 / 1000) X3lo X3hi (292483 / 1000000) (300301 / 1000000) (300302 / 1000000) = true ∧
    X3hi + 2 * E13 ≤ 1 ∧ 0 ≤ l1lo ∧ 0 ≤ l2lo ∧ 0 ≤ l3lo := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

end KtMinor45

namespace KtMinor45

open Real

lemma log_between {num den : ℝ} {qlo qhi : ℚ} (hden : 0 < den) (hlo : (qlo : ℝ) * den ≤ num)
    (hhi : num ≤ (qhi : ℝ) * den) (hq1 : 1 ≤ qlo) :
    ((logLo qlo : ℚ) : ℝ) ≤ Real.log (num / den) ∧ Real.log (num / den) ≤ ((logHi qhi : ℚ) : ℝ) := by
  have hq1' : (1 : ℝ) ≤ qlo := by exact_mod_cast hq1
  have hr1 : (qlo : ℝ) ≤ num / den := by rw [le_div_iff₀ hden]; exact hlo
  have hr2 : num / den ≤ qhi := by rw [div_le_iff₀ hden]; exact hhi
  have hqhi : (1 : ℚ) ≤ qhi := by
    have : (qlo : ℝ) ≤ qhi := le_trans hr1 hr2
    exact_mod_cast le_trans hq1' this
  have l1 := (log_sound qlo hq1).1
  have l2 := (log_sound qhi hqhi).2
  constructor
  · exact le_trans l1 (Real.log_le_log (by linarith) hr1)
  · exact le_trans (Real.log_le_log (by linarith) hr2) l2

/-- `R_j = ⌈ρ_j c⌉`. -/
noncomputable def R13 (c : ℝ) (j : ℕ) : ℕ :=
  if j = 1 then ⌈(305 / 1000 : ℝ) * c⌉₊ else if j = 2 then ⌈(351 / 1000 : ℝ) * c⌉₊ else ⌈(389 / 1000 : ℝ) * c⌉₊

/-- `Y_j = ⌈σ_j c⌉`. -/
noncomputable def Y13 (c : ℝ) (j : ℕ) : ℤ := if j = 1 then ⌈(485 / 1000 : ℝ) * c⌉ else ⌈(903 / 1000 : ℝ) * c⌉

section Bounds13

variable {c : ℝ} (hc : (10 : ℝ) ^ 16 ≤ c)
include hc

lemma c_pos13 : 0 < c := lt_of_lt_of_le (by positivity) hc

lemma E_c : ((E13 : ℚ) : ℝ) * c ≥ 2 := by
  unfold E13; push_cast
  have : (1 : ℝ) / 10 ^ 15 * 10 ^ 16 = 10 := by norm_num
  nlinarith

lemma natCeil_bounds {ρ : ℝ} (hρ : 0 ≤ ρ) : ρ * c ≤ (⌈ρ * c⌉₊ : ℝ) ∧ (⌈ρ * c⌉₊ : ℝ) < ρ * c + 1 :=
  ⟨Nat.le_ceil _, Nat.ceil_lt_add_one (mul_nonneg hρ (c_pos13 hc).le)⟩

lemma rr13_bounds {j : ℕ} (hj1 : 1 ≤ j) (hj3 : j ≤ 3) :
    let ρ : ℚ := if j = 1 then 305 / 1000 else if j = 2 then 351 / 1000 else 389 / 1000
    (ρ : ℝ) * c ≤ rr (R13 c) j ∧ rr (R13 c) j ≤ ((ρ + E13 : ℚ) : ℝ) * c ∧
      (ρ : ℝ) * c ≤ (R13 c j : ℝ) ∧ (R13 c j : ℝ) ≤ ((ρ + E13 : ℚ) : ℝ) * c := by
  intro ρ
  have hE := E_c hc
  have hρ0 : (0 : ℝ) ≤ ρ := by
    have : (0 : ℚ) ≤ ρ := by simp only [ρ]; split_ifs <;> norm_num
    exact_mod_cast this
  have hR : (R13 c j : ℝ) = ⌈(ρ : ℝ) * c⌉₊ := by
    unfold R13; simp only [ρ]
    split_ifs <;> push_cast <;> rfl
  obtain ⟨h1, h2⟩ := natCeil_bounds hc hρ0
  unfold rr
  rw [hR]
  push_cast
  refine ⟨by linarith, by linarith, h1, by linarith⟩

lemma rr_ceil {ρ : ℝ} (hρ0 : 0 ≤ ρ) {j : ℕ} (hR : R13 c j = ⌈ρ * c⌉₊) :
    ρ * c ≤ rr (R13 c) j ∧ rr (R13 c) j ≤ (ρ + ((E13 : ℚ) : ℝ)) * c ∧
      ρ * c ≤ (R13 c j : ℝ) ∧ (R13 c j : ℝ) ≤ (ρ + ((E13 : ℚ) : ℝ)) * c := by
  have hE := E_c hc
  obtain ⟨h1, h2⟩ := natCeil_bounds hc hρ0
  unfold rr
  rw [hR]
  refine ⟨by linarith, by linarith, h1, by linarith⟩

lemma Y13_bounds :
    (485 / 1000 : ℝ) * c ≤ (Y13 c 1 : ℝ) ∧ (Y13 c 1 : ℝ) ≤ ((485 / 1000 + E13 : ℚ) : ℝ) * c ∧
    (903 / 1000 : ℝ) * c ≤ (Y13 c 2 : ℝ) ∧ (Y13 c 2 : ℝ) ≤ ((903 / 1000 + E13 : ℚ) : ℝ) * c := by
  have hE := E_c hc
  unfold Y13
  simp only [if_pos rfl, show (2 : ℕ) ≠ 1 by norm_num, if_false]
  have a1 := Int.le_ceil ((485 / 1000 : ℝ) * c)
  have a2 := Int.ceil_lt_add_one ((485 / 1000 : ℝ) * c)
  have a3 := Int.le_ceil ((903 / 1000 : ℝ) * c)
  have a4 := Int.ceil_lt_add_one ((903 / 1000 : ℝ) * c)
  push_cast
  refine ⟨a1, by linarith, a3, by linarith⟩

/-- **(H1)**: slope data. -/
theorem slope13 : IsSlopeData c 3 (R13 c) (Y13 c) := by
  have hc0 := c_pos13 hc
  have hE := E_c hc
  have hE' : ((E13 : ℚ) : ℝ) = 1 / 10 ^ 15 := by unfold E13; push_cast; ring
  obtain ⟨r1a, r1b, -, -⟩ := rr13_bounds hc (j := 1) le_rfl (by norm_num)
  obtain ⟨y1a, y1b, y2a, y2b⟩ := Y13_bounds hc
  simp only [if_pos rfl] at r1a r1b
  push_cast at r1a r1b y1b y2b
  rw [hE'] at r1b y1b y2b
  refine ⟨by norm_num, ?_, ?_, ?_, ?_, ?_⟩
  · intro j h1 h2
    unfold R13
    split_ifs <;> exact Nat.one_le_iff_ne_zero.mpr (by
      rw [Ne, Nat.ceil_eq_zero, not_le]; positivity)
  · intro j h1 h2
    have : j = 1 := by omega
    subst this
    have : (Y13 c 1 : ℝ) < Y13 c 2 := by nlinarith
    exact_mod_cast this
  · nlinarith
  · intro _; nlinarith
  · intro _; nlinarith

end Bounds13

end KtMinor45

namespace KtMinor45

open Real

lemma ratio_lo {num den a b c : ℝ} (ha : 0 ≤ a) (hb : 0 < b) (hc0 : 0 < c) (hnum : a * c ≤ num)
    (hden : den ≤ b * c) : (a / b) * den ≤ num := by
  calc (a / b) * den ≤ (a / b) * (b * c) := mul_le_mul_of_nonneg_left hden (by positivity)
    _ = a * c := by field_simp
    _ ≤ num := hnum

lemma ratio_hi {num den a b c : ℝ} (ha : 0 ≤ a) (hb : 0 < b) (hc0 : 0 < c) (hnum : num ≤ a * c)
    (hden : b * c ≤ den) : num ≤ (a / b) * den := by
  calc num ≤ a * c := hnum
    _ = (a / b) * (b * c) := by field_simp
    _ ≤ (a / b) * den := mul_le_mul_of_nonneg_left hden (by positivity)

section Bounds13b

variable {c : ℝ} (hc : (10 : ℝ) ^ 16 ≤ c)
include hc

set_option maxHeartbeats 2000000 in
/-- Bounds for `v_1, v_2, v_3`. -/
theorem vv13_bounds :
    (X1lo : ℝ) * c ≤ vv c 3 (R13 c) (Y13 c) 1 ∧ vv c 3 (R13 c) (Y13 c) 1 ≤ (X1hi : ℝ) * c ∧
    (X2lo : ℝ) * c ≤ vv c 3 (R13 c) (Y13 c) 2 ∧ vv c 3 (R13 c) (Y13 c) 2 ≤ (X2hi : ℝ) * c ∧
    (X3lo : ℝ) * c ≤ vv c 3 (R13 c) (Y13 c) 3 ∧ vv c 3 (R13 c) (Y13 c) 3 ≤ (X3hi : ℝ) * c := by
  have hc0 := c_pos13 hc
  obtain ⟨_, _, _, _, h1, h2, h3⟩ := chk13_lev
  have h1' : (0 : ℝ) ≤ l1lo := by exact_mod_cast h1
  have h2' : (0 : ℝ) ≤ l2lo := by exact_mod_cast h2
  have h3' : (0 : ℝ) ≤ l3lo := by exact_mod_cast h3
  obtain ⟨r1a, r1b, -, -⟩ := rr_ceil hc (ρ := 305 / 1000) (by norm_num) (j := 1) (by unfold R13; simp)
  obtain ⟨r2a, r2b, -, -⟩ := rr_ceil hc (ρ := 351 / 1000) (by norm_num) (j := 2) (by unfold R13; simp)
  obtain ⟨r3a, r3b, -, -⟩ := rr_ceil hc (ρ := 389 / 1000) (by norm_num) (j := 3) (by unfold R13; simp)
  obtain ⟨y1a, y1b, y2a, y2b⟩ := Y13_bounds hc
  have hY0 : Yr c 3 (R13 c) (Y13 c) 0 = rr (R13 c) 1 := Yr_zero
  have hY1 : Yr c 3 (R13 c) (Y13 c) 1 = (Y13 c 1 : ℝ) := by unfold Yr; simp
  have hY2 : Yr c 3 (R13 c) (Y13 c) 2 = (Y13 c 2 : ℝ) := by unfold Yr; simp
  have hY3 : Yr c 3 (R13 c) (Y13 c) 3 = 2 * c + 1 := by unfold Yr; simp
  have hE := E_c hc
  have hE0 : (0 : ℝ) ≤ ((E13 : ℚ) : ℝ) := by unfold E13; positivity
  have hr1pos : 0 < rr (R13 c) 1 := rr_pos 1
  -- the logarithms
  obtain ⟨g1, g1'⟩ := log_between (num := (Y13 c 1 : ℝ)) (den := rr (R13 c) 1)
    (qlo := (485 / 1000) / (305 / 1000 + E13)) (qhi := (485 / 1000 + E13) / (305 / 1000)) hr1pos
    (by push_cast; exact ratio_lo (by norm_num) (by positivity) hc0 y1a (by push_cast at r1b; exact r1b))
    (by push_cast; exact ratio_hi (by positivity) (by norm_num) hc0 (by push_cast at y1b; exact y1b) r1a)
    (by unfold E13; norm_num)
  have hY1pos : (0 : ℝ) < Y13 c 1 := by nlinarith
  obtain ⟨g2, g2'⟩ := log_between (num := (Y13 c 2 : ℝ)) (den := (Y13 c 1 : ℝ))
    (qlo := (903 / 1000) / (485 / 1000 + E13)) (qhi := (903 / 1000 + E13) / (485 / 1000)) hY1pos
    (by push_cast; exact ratio_lo (by norm_num) (by positivity) hc0 y2a (by push_cast at y1b; exact y1b))
    (by push_cast; exact ratio_hi (by positivity) (by norm_num) hc0 (by push_cast at y2b; exact y2b) y1a)
    (by unfold E13; norm_num)
  have hY2pos : (0 : ℝ) < Y13 c 2 := by nlinarith
  obtain ⟨g3, g3'⟩ := log_between (num := 2 * c + 1) (den := (Y13 c 2 : ℝ))
    (qlo := 2 / (903 / 1000 + E13)) (qhi := (2 + E13) / (903 / 1000)) hY2pos
    (by push_cast; exact ratio_lo (by norm_num) (by positivity) hc0 (by linarith) (by push_cast at y2b; exact y2b))
    (by push_cast; exact ratio_hi (by positivity) (by norm_num) hc0 (by push_cast at hE ⊢; nlinarith) y2a)
    (by unfold E13; norm_num)
  rw [← hY1, ← hY0] at g1 g1'
  rw [← hY2, ← hY1] at g2 g2'
  rw [← hY3, ← hY2] at g3 g3'
  -- `v_1 = r_1 (1 + log(Y_1/r_1))`, `v_2 = v_1 + r_2 log(Y_2/Y_1)`, `v_3 = v_2 + r_3 log((2c+1)/Y_2)`
  have ev1 : vv c 3 (R13 c) (Y13 c) 1 = rr (R13 c) 1 * (1 + Real.log (Yr c 3 (R13 c) (Y13 c) 1 /
      Yr c 3 (R13 c) (Y13 c) 0)) := by simp only [vv]; ring
  have ev2 : vv c 3 (R13 c) (Y13 c) 2 = vv c 3 (R13 c) (Y13 c) 1 + rr (R13 c) 2 *
      Real.log (Yr c 3 (R13 c) (Y13 c) 2 / Yr c 3 (R13 c) (Y13 c) 1) := rfl
  have ev3 : vv c 3 (R13 c) (Y13 c) 3 = vv c 3 (R13 c) (Y13 c) 2 + rr (R13 c) 3 *
      Real.log (Yr c 3 (R13 c) (Y13 c) 3 / Yr c 3 (R13 c) (Y13 c) 2) := rfl
  set L1 := Real.log (Yr c 3 (R13 c) (Y13 c) 1 / Yr c 3 (R13 c) (Y13 c) 0)
  set L2 := Real.log (Yr c 3 (R13 c) (Y13 c) 2 / Yr c 3 (R13 c) (Y13 c) 1)
  set L3 := Real.log (Yr c 3 (R13 c) (Y13 c) 3 / Yr c 3 (R13 c) (Y13 c) 2)
  have hL1 : (l1lo : ℝ) ≤ L1 ∧ L1 ≤ l1hi := ⟨g1, g1'⟩
  have hL2 : (l2lo : ℝ) ≤ L2 ∧ L2 ≤ l2hi := ⟨g2, g2'⟩
  have hL3 : (l3lo : ℝ) ≤ L3 ∧ L3 ≤ l3hi := ⟨g3, g3'⟩
  simp only [X1lo, X1hi, X2lo, X2hi, X3lo, X3hi]
  push_cast at r1a r1b r2a r2b r3a r3b ⊢
  have p1 : (305 / 1000 : ℝ) * c * (1 + l1lo) ≤ vv c 3 (R13 c) (Y13 c) 1 := by
    rw [ev1]; exact mul_le_mul r1a (by linarith) (by linarith) hr1pos.le
  have p2 : vv c 3 (R13 c) (Y13 c) 1 ≤ (305 / 1000 + E13) * c * (1 + l1hi) := by
    rw [ev1]; exact mul_le_mul r1b (by linarith) (by linarith) (by positivity)
  have q1 : (351 / 1000 : ℝ) * c * l2lo ≤ rr (R13 c) 2 * L2 :=
    mul_le_mul r2a hL2.1 h2' (rr_pos 2).le
  have q2 : rr (R13 c) 2 * L2 ≤ (351 / 1000 + E13) * c * l2hi :=
    mul_le_mul r2b hL2.2 (by linarith) (by positivity)
  have s1 : (389 / 1000 : ℝ) * c * l3lo ≤ rr (R13 c) 3 * L3 :=
    mul_le_mul r3a hL3.1 h3' (rr_pos 3).le
  have s2 : rr (R13 c) 3 * L3 ≤ (389 / 1000 + E13) * c * l3hi :=
    mul_le_mul r3b hL3.2 (by linarith) (by positivity)
  refine ⟨by linarith, by linarith, ?_, ?_, ?_, ?_⟩
  · rw [ev2]; linarith
  · rw [ev2]; linarith
  · rw [ev3, ev2]; linarith
  · rw [ev3, ev2]; linarith

end Bounds13b

end KtMinor45

namespace KtMinor45

open Real

lemma Rt_ge_of {r y : ℝ} {Rn : ℕ} (hr : r = (Rn : ℝ) + 1 / 2) (hy : r ≤ y) :
    (Rn : ℤ) ≤ ⌊r * (1 - 1 / (2 * y))⌋ := by
  rw [Int.le_floor]
  have hr0 : 0 < r := by rw [hr]; positivity
  have hy0 : 0 < y := lt_of_lt_of_le hr0 hy
  have : r / (2 * y) ≤ 1 / 2 := by rw [div_le_iff₀ (by positivity)]; linarith
  have e : r * (1 - 1 / (2 * y)) = r - r / (2 * y) := by field_simp
  push_cast; rw [e]; linarith

section Level13

variable {c : ℝ} (hc : (10 : ℝ) ^ 16 ≤ c)
include hc

/-- The bounds for one level `j` (from `levchk`). -/
theorem level13 {V : ℤ} {Rn : ℕ} {v : ℝ} (ρ Xlo Xhi α pm pp : ℚ) (hchk : levchk ρ Xlo Xhi α pm pp = true)
    (hρ : (1 : ℚ) / 10 ≤ ρ) (hα : (1 : ℚ) / 100 ≤ α) (hpm0 : 0 ≤ pm) (hpp0 : 0 ≤ pp)
    (hv1 : (Xlo : ℝ) * c ≤ v) (hv2 : v ≤ (Xhi : ℝ) * c) (hV : V = ⌈v + 2 / 3⌉ - 1)
    (hR1 : (ρ : ℝ) * c ≤ Rn) (hR2 : (Rn : ℝ) ≤ ((ρ + E13 : ℚ) : ℝ) * c) :
    (α : ℝ) * c ≤ hT V Rn ∧ (pm : ℝ) ≤ piLo V Rn ∧ piLo V Rn ≤ pp ∧
      4999 / 10000 ≤ piHi V Rn ∧ (1 : ℤ) ≤ Rn ∧ 2 ≤ V - Rn := by
  unfold levchk at hchk
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
  obtain ⟨⟨⟨⟨hα0, hαX⟩, hX0⟩, hpm⟩, hpp⟩ := hchk
  have hc0 := c_pos13 hc
  have hE := E_c hc
  have hE0 : (0 : ℝ) ≤ ((E13 : ℚ) : ℝ) := by unfold E13; positivity
  -- `V ∈ [v - 1/3, v + 2/3)`
  have hV1 : v - 1 / 3 ≤ (V : ℝ) := by
    have := Int.le_ceil (v + 2 / 3); rw [hV]; push_cast; linarith
  have hV2 : (V : ℝ) < v + 2 / 3 := by
    have := Int.ceil_lt_add_one (v + 2 / 3); rw [hV]; push_cast; linarith
  -- cast the rational facts
  have hαX' : (α : ℝ) ≤ ((Xlo : ℝ) - ρ - 3 * (E13 : ℝ)) / 2 := by exact_mod_cast hαX
  have hX0' : (0 : ℝ) < (Xlo : ℝ) - E13 := by exact_mod_cast hX0
  have hpm' : (pm : ℝ) ≤ (((Xlo : ℝ) - ρ - 3 * (E13 : ℝ)) / 2) / ((Xhi : ℝ) + E13) := by exact_mod_cast hpm
  have hpp' : (((Xhi : ℝ) - ρ + E13) / 2) / ((Xlo : ℝ) - E13) ≤ pp := by exact_mod_cast hpp
  have hρ' : (((1 : ℚ) / 10 : ℚ) : ℝ) ≤ ρ := by exact_mod_cast hρ
  have hα' : (((1 : ℚ) / 100 : ℚ) : ℝ) ≤ α := by exact_mod_cast hα
  have hpm0' : (0 : ℝ) ≤ pm := by exact_mod_cast hpm0
  have hpp0' : (0 : ℝ) ≤ pp := by exact_mod_cast hpp0
  push_cast at hρ' hα'
  push_cast at hR2
  -- `V ≥ (Xlo - E) c > 0` and `V ≤ (Xhi + E) c`
  have hVlo : ((Xlo : ℝ) - E13) * c ≤ V := by nlinarith
  have hVhi : (V : ℝ) ≤ ((Xhi : ℝ) + E13) * c := by nlinarith
  have hVpos : (0 : ℝ) < V := lt_of_lt_of_le (by positivity) hVlo
  -- `h ≥ (Xlo - ρ - 3E) c / 2 ≥ α c`
  have hhT : hT V Rn = ((V : ℝ) - Rn - 1) / 2 := by unfold hT; push_cast; ring
  have hh1 : ((Xlo : ℝ) - ρ - 3 * E13) / 2 * c ≤ hT V Rn := by rw [hhT]; nlinarith
  have hh2 : hT V Rn ≤ ((Xhi : ℝ) - ρ + E13) / 2 * c := by rw [hhT]; nlinarith
  have hαc : (α : ℝ) * c ≤ hT V Rn := le_trans (mul_le_mul_of_nonneg_right hαX' hc0.le) hh1
  have hbig : (2500 : ℝ) ≤ hT V Rn := by nlinarith
  have hR1' : (1 : ℝ) ≤ Rn := by nlinarith
  refine ⟨hαc, ?_, ?_, ?_, by exact_mod_cast hR1', ?_⟩
  · -- `π_lo ≥ p⁻`
    unfold piLo
    rw [le_div_iff₀ hVpos]
    calc (pm : ℝ) * V ≤ (pm : ℝ) * (((Xhi : ℝ) + E13) * c) :=
          mul_le_mul_of_nonneg_left hVhi hpm0'
      _ ≤ ((Xlo : ℝ) - ρ - 3 * E13) / 2 * c := by
          have hpos : (0 : ℝ) < (Xhi : ℝ) + E13 := by nlinarith
          rw [le_div_iff₀ hpos] at hpm'
          nlinarith
      _ ≤ hT V Rn := hh1
  · -- `π_lo ≤ p⁺`
    unfold piLo
    rw [div_le_iff₀ hVpos]
    have : ((Xhi : ℝ) - ρ + E13) / 2 ≤ pp * ((Xlo : ℝ) - E13) := by
      rw [div_le_iff₀ hX0'] at hpp'; linarith
    calc hT V Rn ≤ ((Xhi : ℝ) - ρ + E13) / 2 * c := hh2
      _ ≤ pp * ((Xlo : ℝ) - E13) * c := mul_le_mul_of_nonneg_right this hc0.le
      _ ≤ pp * V := by
          have := mul_le_mul_of_nonneg_left hVlo hpp0'
          linarith
  · -- `π_hi = h/(2h+1) ≥ 0.4999`
    unfold piHi
    have e : (V : ℝ) - Rn = 2 * hT V Rn + 1 := by rw [hhT]; ring
    push_cast
    rw [e, le_div_iff₀ (by linarith)]
    linarith
  · have : (2 : ℝ) ≤ (V : ℝ) - Rn := by rw [hhT] at hbig; linarith
    exact_mod_cast this

end Level13

end KtMinor45

namespace KtMinor45

open Real

universe u'

/-- The last step of the proof of Lemma 13 for one level `j`. -/
theorem finish13 {t : ℕ} (hlam : 80 ≤ Real.log t) {W : Type u'} [Fintype W] [DecidableEq W]
    (G₀ : SimpleGraph W) [DecidableRel G₀.Adj] (V : ℤ) (Rn : ℕ) (hne : 0 < Fintype.card W)
    (hV : (Fintype.card W : ℤ) ≤ V) (hδ : ∀ x, (Rn : ℤ) - 1 ≤ 2 * (G₀.degree x : ℤ) - Fintype.card W)
    (α pm pp gl : ℚ) (ks : ℕ) (hks : 4 ≤ ks) (hpm0 : 0 < pm) (hpm1 : pm ≤ 1) (hpp0 : 0 < pp)
    (hpp1 : pp < 4999 / 10000) (hα01 : 0 < α ∧ α < 1) (hgl : 0 < gl)
    (hαc : (α : ℝ) * (4.5 * t * √(Real.log t)) ≤ hT V Rn)
    (hpm : (pm : ℝ) ≤ piLo V Rn) (hpp : piLo V Rn ≤ pp) (hhi : 4999 / 10000 ≤ piHi V Rn)
    (hR : (1 : ℤ) ≤ Rn)
    (c3 : h3chk α = true) (c4 : h4chk α gl = true) (c5 : h5chk pm ks = true) (c6 : h6chk pm ks = true)
    (cg : gamchk pp gl = true) (ht4 : 4 ≤ t) :
    HasKMinor G₀ (t - 2) := by
  obtain ⟨H3a, H3b⟩ := H3_of α c3
  have H4 := H4_of α gl hα01.1 hα01.2 hgl c4
  have H5 := H5_of pm ks hpm0 hpm1 (by omega) c5
  have H6 := H6_of pm ks hpm0 hks c6
  have hΓ := Gam_of pp gl hpp0 hpp1 cg
  have hα0 : (0 : ℝ) < α := by exact_mod_cast hα01.1
  have hgl' : (0 : ℝ) < gl := by exact_mod_cast hgl
  have ht1 : (1 : ℝ) ≤ t := by exact_mod_cast (show 1 ≤ t by omega)
  -- `h ≥ α c ≥ t`, so `h ≥ 1` and `Λ_h ≥ log t ≥ 80`
  have hsl : √80 ≤ √(Real.log t) := Real.sqrt_le_sqrt hlam
  have hth : (t : ℝ) ≤ hT V Rn := by
    have h1 : 1 ≤ 4.5 * (α : ℝ) * √(Real.log t) := le_trans H3a (by nlinarith)
    have : (t : ℝ) * 1 ≤ t * (4.5 * α * √(Real.log t)) := mul_le_mul_of_nonneg_left h1 (by linarith)
    nlinarith
  have hΛ : 80 ≤ LamH V Rn := by
    unfold LamH
    have : Real.log t ≤ Real.log (2 * Real.exp 1 * hT V Rn) := by
      apply Real.log_le_log (by linarith)
      have : (1 : ℝ) ≤ 2 * Real.exp 1 := by have := Real.add_one_le_exp 1; linarith
      nlinarith
    linarith
  have hC : CanonHyp V Rn := ⟨hR, by linarith, hΛ⟩
  have hkf := canon_kf hC pm ks (by exact_mod_cast hpm0) hpm (by omega) H5
  have hA := canon_A hC pm ks (by exact_mod_cast hpm0) hpm hks hkf H6
  have hpp1' : ((pp : ℚ) : ℝ) ≤ ((4999 / 10000 : ℚ) : ℝ) := by exact_mod_cast hpp1.le
  push_cast at hpp1'
  have hN := canon_N hC pp hpp hpp1' hhi
  have hcount := N_gt_t (t := t) (α := α) (gl := gl) (Γ := GamI pp) (hh := hT V Rn) hlam hα0 hαc H3a H3b
    H4 hΓ hgl'
  have hm : ((t - 3 : ℕ) : ℝ) < NT V Rn (PC V Rn) (κC V Rn) (bC V Rn) := by
    have : ((t - 3 : ℕ) : ℝ) ≤ t := by exact_mod_cast (show t - 3 ≤ t by omega)
    unfold LamH at hN
    linarith
  have := lemma_threshold V Rn hR hC.hVR (t - 3) (by omega) (PC V Rn) (κC V Rn) (bC V Rn)
    (canon_isThreshold hC) hA hm G₀ hne hV hδ
  rwa [show t - 3 + 1 = t - 2 by omega] at this

end KtMinor45

namespace KtMinor45

open Real

universe u''

lemma big_of_log {t : ℕ} (hlam : 80 ≤ Real.log t) : (10 : ℝ) ^ 16 ≤ t := by
  have ht0 : (0 : ℝ) < t := by
    by_contra h; push Not at h
    have : (t : ℝ) = 0 := le_antisymm h (Nat.cast_nonneg t)
    rw [this, Real.log_zero] at hlam; linarith
  have h1 : Real.exp 80 ≤ t := by rw [← Real.exp_log ht0]; exact Real.exp_le_exp.mpr hlam
  have h2 : (2 : ℝ) ^ 80 ≤ Real.exp 80 := by
    have : Real.exp 80 = Real.exp 1 ^ 80 := by rw [← Real.exp_nat_mul]; norm_num
    rw [this]
    exact pow_le_pow_left₀ (by norm_num) (by have := Real.exp_one_gt_d9; linarith) 80
  have h3 : (10 : ℝ) ^ 16 ≤ 2 ^ 80 := by norm_num
  linarith

set_option maxHeartbeats 1000000 in
/-- **Lemma 13.** For every integer `t` with `log t ≥ 80`, every graph `G` with
`d(G) ≥ 4.5 t √(log t)` has a `K_t` minor. -/
theorem lemma_large (t : ℕ) (hlam : 80 ≤ Real.log t) {X : Type u''} [Fintype X]
    (G : SimpleGraph X) (hd : 4.5 * t * √(Real.log t) ≤ density G) : HasKMinor G t := by
  classical
  have htb := big_of_log hlam
  set c := 4.5 * (t : ℝ) * √(Real.log t) with hcdef
  have hsl : √80 ≤ √(Real.log t) := Real.sqrt_le_sqrt hlam
  have hs80 := sqrt80_ge
  have hct : (t : ℝ) ≤ c := by
    have : (1 : ℝ) ≤ 4.5 * √(Real.log t) := by nlinarith
    have := mul_le_mul_of_nonneg_left this (show (0 : ℝ) ≤ t by positivity)
    rw [hcdef]; linarith
  have hc : (10 : ℝ) ^ 16 ≤ c := le_trans htb hct
  have hc0 : 0 < c := c_pos13 hc
  have ht4 : 4 ≤ t := by
    have : (4 : ℝ) ≤ t := le_trans (by norm_num) htb
    exact_mod_cast this
  -- Lemma 3, then Lemma 10 with the three slopes
  obtain ⟨W, instW, instEqW, G₁, instAdj, z, hG₁G, hv1, hv2, hδ, hK1⟩ := lemma_red1 G c hc0 hd
  obtain ⟨b1a, b1b, b2a, b2b, b3a, b3b⟩ := vv13_bounds hc
  obtain ⟨_, _, _, h3E, _, _, _⟩ := chk13_lev
  have hE := E_c hc
  have hv3 : vv c 3 (R13 c) (Y13 c) 3 ≤ ⌊c⌋₊ := by
    have h3E' : ((X3hi + 2 * E13 : ℚ) : ℝ) ≤ ((1 : ℚ) : ℝ) := by exact_mod_cast h3E
    push_cast at h3E'
    have hfl : c - 1 < (⌊c⌋₊ : ℝ) := by have := Nat.lt_floor_add_one c; linarith
    nlinarith
  obtain ⟨Y', instY, instEqY, J, instAdjJ, u, hJ, hG₀ne, ⟨j, hj1, hj3, hVj, hRj⟩, hK2⟩ :=
    lemma_slopes c hc0 3 (R13 c) (Y13 c) (slope13 hc) hv3 (G₁.induce (G₁.neighborSet z)) hv1 hv2 hδ
  set G₀ := J.induce (J.neighborSet u)
  obtain ⟨y1a, y1b, y2a, y2b⟩ := Y13_bounds hc
  obtain ⟨r1a, r1b, R1a, R1b⟩ := rr_ceil hc (ρ := 305 / 1000) (by norm_num) (j := 1) (by unfold R13; simp)
  obtain ⟨r2a, r2b, R2a, R2b⟩ := rr_ceil hc (ρ := 351 / 1000) (by norm_num) (j := 2) (by unfold R13; simp)
  obtain ⟨r3a, r3b, R3a, R3b⟩ := rr_ceil hc (ρ := 389 / 1000) (by norm_num) (j := 3) (by unfold R13; simp)
  have hE0 : (0 : ℝ) ≤ ((E13 : ℚ) : ℝ) := by unfold E13; positivity
  have hE' : ((E13 : ℚ) : ℝ) ≤ 1 / 1000 := by unfold E13; norm_num
  -- `R̃_j ≥ R_j`, so `2δ(G₀) - v(G₀) ≥ R_j - 1`
  have hRt : (R13 c j : ℤ) ≤ Rt (R13 c) (Y13 c) j := by
    unfold Rt
    apply Rt_ge_of rfl
    interval_cases j
    · simp only [Yp, Nat.sub_self, if_true]; push_cast; linarith
    · simp only [Yp, show (2 - 1 : ℕ) = 1 by rfl, one_ne_zero, if_false]; nlinarith
    · simp only [Yp, show (3 - 1 : ℕ) = 2 by rfl, two_ne_zero, if_false]
      have : (Y13 c 2 : ℝ) = ((Y13 c 2 : ℤ) : ℝ) := rfl
      nlinarith
  have hδ' : ∀ x, (R13 c j : ℤ) - 1 ≤ 2 * (G₀.degree x : ℤ) - Fintype.card (J.neighborSet u) := by
    intro x
    have h1 : Rt (R13 c) (Y13 c) j - 1 ≤ 2 * (G₀.degree x : ℤ) - Fintype.card (J.neighborSet u) := by
      convert hRj x
    omega
  have hcore : HasKMinor G₀ (t - 2) := by
    interval_cases j
    · obtain ⟨c3, c4, c5, c6, cg⟩ := chk13_1
      obtain ⟨l1, -, -, -, -, -, -⟩ := chk13_lev
      obtain ⟨hα, hpm, hpp, hhi, hR, -⟩ := level13 hc (V := VV c 3 (R13 c) (Y13 c) 1) (Rn := R13 c 1)
        (305 / 1000) X1lo X1hi (70735 / 1000000) (158431 / 1000000) (158433 / 1000000) l1
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) b1a b1b rfl (by push_cast; exact R1a)
        (by push_cast; exact R1b)
      exact finish13 hlam G₀ _ _ hG₀ne hVj hδ' _ _ _ _ 7 (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) ⟨by norm_num, by norm_num⟩ (by norm_num) hα hpm hpp hhi hR
        c3 c4 c5 c6 cg ht4
    · obtain ⟨c3, c4, c5, c6, cg⟩ := chk13_2
      obtain ⟨-, l2, -, -, -, -, -⟩ := chk13_lev
      obtain ⟨hα, hpm, hpp, hhi, hR, -⟩ := level13 hc (V := VV c 3 (R13 c) (Y13 c) 2) (Rn := R13 c 2)
        (351 / 1000) X2lo X2hi (156821 / 1000000) (235948 / 1000000) (235949 / 1000000) l2
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) b2a b2b rfl (by push_cast; exact R2a)
        (by push_cast; exact R2b)
      exact finish13 hlam G₀ _ _ hG₀ne hVj hδ' _ _ _ _ 8 (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) ⟨by norm_num, by norm_num⟩ (by norm_num) hα hpm hpp hhi hR
        c3 c4 c5 c6 cg ht4
    · obtain ⟨c3, c4, c5, c6, cg⟩ := chk13_3
      obtain ⟨-, -, l3, -, -, -, -⟩ := chk13_lev
      obtain ⟨hα, hpm, hpp, hhi, hR, -⟩ := level13 hc (V := VV c 3 (R13 c) (Y13 c) 3) (Rn := R13 c 3)
        (389 / 1000) X3lo X3hi (292483 / 1000000) (300301 / 1000000) (300302 / 1000000) l3
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) b3a b3b rfl (by push_cast; exact R3a)
        (by push_cast; exact R3b)
      exact finish13 hlam G₀ _ _ hG₀ne hVj hδ' _ _ _ _ 9 (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) ⟨by norm_num, by norm_num⟩ (by norm_num) hα hpm hpp hhi hR
        c3 c4 c5 c6 cg ht4
  have h1 := hK2 (t - 2) (by omega) hcore
  have h2 := hK1 (t - 2 + 1) (by omega) h1
  rwa [show t - 2 + 1 + 1 = t by omega] at h2

end KtMinor45
