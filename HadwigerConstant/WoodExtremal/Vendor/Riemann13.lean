import HadwigerConstant.WoodExtremal.Vendor.CanonN
import HadwigerConstant.WoodExtremal.Vendor.LogBounds

/-!
# A lower bound for `Γ_j` (fact (H4) of Lemma 13)

`Γ(a) = ∫_a^{0.4999} dπ/(π² γ(π))` is bounded below by a right-endpoint Riemann sum (the integrand
is decreasing), with each value bounded below in exact rational arithmetic: a rational lower bound
for `log(1/π)`, a rational upper bound `s` for the square root (checked by `s² ≥ y`), and
`1/√80 ≤ 0.11181`.  Each term is rounded down to a multiple of `2^{-60}`.
-/

set_option linter.unusedVariables false

namespace KtMinor45

open Finset Real

/-- Integer square root by Newton's method with fuel (not trusted: the result is checked). -/
def isqrtAux (n : ℕ) : ℕ → ℕ → ℕ
  | 0, r => r
  | fuel + 1, r => if r * r ≤ n then r else isqrtAux n fuel ((r + n / r) / 2)

/-- A candidate upper bound for `√y` (checked where it is used). -/
def sqrtCand (y : ℚ) : ℚ := ((isqrtAux ((y * 2 ^ 60).ceil.toNat) 200 ((y * 2 ^ 60).ceil.toNat) + 1 : ℕ) : ℚ) / 2 ^ 30

/-- `1/√80 ≤ 0.11181`. -/
def C80 : ℚ := 11181 / 100000

/-- A lower bound for `Δ/(x² γ(x))`. -/
def termLow (x Δ : ℚ) : ℚ :=
  if 0 < logLo (1 / x) ∧ (1 / logLo (1 / x) + 1 / 80) ≤ sqrtCand (1 / logLo (1 / x) + 1 / 80) ^ 2 then
    ((Δ / (x ^ 2 * ((1 + x) * sqrtCand (1 / logLo (1 / x) + 1 / 80) + (2 + x) * C80))) * 2 ^ 60).floor / 2 ^ 60
  else 0

/-- The right-endpoint Riemann sum. -/
def riem (a Δ : ℚ) : ℕ → ℚ
  | 0 => 0
  | n + 1 => riem a Δ n + termLow (a + (n + 1) * Δ) Δ

lemma C80_ge : 1 / √80 ≤ ((C80 : ℚ) : ℝ) := by
  unfold C80
  rw [div_le_iff₀ (by positivity)]
  have h : (8944 / 1000 : ℝ) ≤ √80 := by
    rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
  push_cast
  nlinarith

lemma termLow_le {x Δ : ℚ} (hx0 : 0 < x) (hx1 : x < 1) (hΔ : 0 ≤ Δ) :
    ((termLow x Δ : ℚ) : ℝ) ≤ (Δ : ℝ) * fG x := by
  have hx0' : (0 : ℝ) < x := by exact_mod_cast hx0
  have hx1' : (x : ℝ) < 1 := by exact_mod_cast hx1
  have hfG : 0 ≤ fG x := fG_nonneg hx0'
  unfold termLow
  split_ifs with hc
  · obtain ⟨hL0, hs⟩ := hc
    set L := logLo (1 / x)
    set s := sqrtCand (1 / L + 1 / 80)
    have hLlog : (L : ℝ) ≤ Real.log (1 / x) := by
      have := (log_sound (1 / x) (by rw [le_div_iff₀ hx0]; linarith)).1
      push_cast at this ⊢; exact this
    have hL0' : (0 : ℝ) < L := by exact_mod_cast hL0
    have hs' : ((1 / L + 1 / 80 : ℚ) : ℝ) ≤ ((s ^ 2 : ℚ) : ℝ) := by exact_mod_cast hs
    push_cast at hs'
    have hs0 : (0 : ℝ) ≤ s := by
      have : (0 : ℚ) ≤ s := by unfold s sqrtCand; positivity
      exact_mod_cast this
    -- `√(1/log(1/x) + 1/80) ≤ s`
    have hsq : √(1 / Real.log (1 / x) + 1 / 80) ≤ s := by
      rw [Real.sqrt_le_left hs0]
      have : 1 / Real.log (1 / x) ≤ 1 / (L : ℝ) := one_div_le_one_div_of_le hL0' hLlog
      linarith
    have hgam : gam x ≤ (1 + (x : ℝ)) * s + (2 + x) * ((C80 : ℚ) : ℝ) := by
      unfold gam
      have := mul_le_mul_of_nonneg_left hsq (show (0 : ℝ) ≤ 1 + x by linarith)
      have h2 : (2 + (x : ℝ)) / √80 ≤ (2 + x) * ((C80 : ℚ) : ℝ) := by
        rw [div_eq_mul_one_div]
        exact mul_le_mul_of_nonneg_left C80_ge (by linarith)
      push_cast at this ⊢
      linarith
    have hgpos : 0 < gam x := gam_pos hx0'
    have hq : ((Δ / (x ^ 2 * ((1 + x) * s + (2 + x) * C80)) : ℚ) : ℝ) ≤ (Δ : ℝ) * fG x := by
      unfold fG
      push_cast
      rw [mul_one_div]
      apply div_le_div_of_nonneg_left (by exact_mod_cast hΔ) (by positivity)
      exact mul_le_mul_of_nonneg_left hgam (by positivity)
    have hfl : (((Δ / (x ^ 2 * ((1 + x) * s + (2 + x) * C80)) * 2 ^ 60).floor / 2 ^ 60 : ℚ) : ℝ) ≤
        ((Δ / (x ^ 2 * ((1 + x) * s + (2 + x) * C80)) : ℚ) : ℝ) := by
      have h1 : (((Δ / (x ^ 2 * ((1 + x) * s + (2 + x) * C80)) * 2 ^ 60).floor : ℚ)) ≤
          Δ / (x ^ 2 * ((1 + x) * s + (2 + x) * C80)) * 2 ^ 60 := Int.floor_le _
      have h2 : ((Δ / (x ^ 2 * ((1 + x) * s + (2 + x) * C80)) * 2 ^ 60).floor / 2 ^ 60 : ℚ) ≤
          Δ / (x ^ 2 * ((1 + x) * s + (2 + x) * C80)) := by
        rw [div_le_iff₀ (by positivity)]; exact h1
      exact_mod_cast h2
    exact le_trans hfl hq
  · simp; exact mul_nonneg (by exact_mod_cast hΔ) hfG

/-- `∫_a^{a + nΔ} f ≥ ∑_{i=1}^n Δ f(a + iΔ)` for `f = 1/(π²γ)` on `(0, 1)`. -/
lemma integral_ge_riem {a Δ : ℚ} (ha : 0 < a) (hΔ : 0 ≤ Δ) :
    ∀ n : ℕ, (a : ℝ) + n * Δ < 1 → ((riem a Δ n : ℚ) : ℝ) ≤ ∫ x in (a : ℝ)..(a + n * Δ), fG x := by
  have ha' : (0 : ℝ) < a := by exact_mod_cast ha
  have hΔ' : (0 : ℝ) ≤ Δ := by exact_mod_cast hΔ
  intro n
  induction n with
  | zero => intro _; simp [riem]
  | succ n ih =>
    intro hn
    push_cast at hn
    have hn' : (a : ℝ) + n * Δ < 1 := by nlinarith
    have ih' := ih hn'
    have hx0 : (0 : ℚ) < a + (n + 1) * Δ := by positivity
    have hx1 : a + ((n : ℚ) + 1) * Δ < 1 := by exact_mod_cast hn
    have ht := termLow_le hx0 hx1 hΔ
    have hle1 : (a : ℝ) ≤ a + n * Δ := by nlinarith
    have hle2 : (a : ℝ) + n * Δ ≤ a + (n + 1) * Δ := by nlinarith
    push_cast
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (fG_intervalIntegrable ha' hle1 (by linarith))
      (fG_intervalIntegrable (by linarith) hle2 (by linarith))]
    -- the last piece is at least `Δ f(a + (n+1)Δ)`
    have hpiece : (Δ : ℝ) * fG (a + (n + 1) * Δ) ≤ ∫ x in (a : ℝ) + n * Δ..(a + (n + 1) * Δ), fG x := by
      have hc : ∫ _x in (a : ℝ) + n * Δ..(a + (n + 1) * Δ), fG (a + (n + 1) * Δ) =
          (Δ : ℝ) * fG (a + (n + 1) * Δ) := by
        rw [intervalIntegral.integral_const, smul_eq_mul]; ring
      rw [← hc]
      apply intervalIntegral.integral_mono_on hle2 intervalIntegrable_const
        (fG_intervalIntegrable (by linarith) hle2 (by linarith))
      intro x hx
      exact fG_anti ⟨by linarith [hx.1], by linarith [hx.2]⟩ ⟨by nlinarith, by linarith⟩ hx.2
    simp only [riem]
    push_cast at ht ⊢
    linarith

end KtMinor45
