import Mathlib

/-!
# The zero-part rank inequality in Nguyen's easy branch

The quadratic after clearing the positive list-rank denominator is
nonpositive at both endpoints tau and k-1. Its exact interpolation
identity proves the same bound throughout that interval.
-/

set_option autoImplicit false
namespace HadwigerConstant.Nguyen

/-- A monic quadratic lies below the larger endpoint value on an interval. -/
theorem quadratic_nonpos_between {a b M B x : ℝ} (hax : a ≤ x) (hxb : x ≤ b)
    (ha : a ^ 2 - M * a + B ≤ 0) (hb : b ^ 2 - M * b + B ≤ 0) :
    x ^ 2 - M * x + B ≤ 0 := by
  by_cases hab : a = b
  · have hx : x = a := by linarith
    simpa only [hx] using ha
  have hba : 0 < b - a := by
    by_contra hn
    apply hab
    linarith
  have h1 := mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ b - x by linarith) ha
  have h2 := mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ x - a by linarith) hb
  have h3 := mul_nonneg (mul_nonneg (show 0 ≤ x - a by linarith)
    (show 0 ≤ b - x by linarith)) hba.le
  have hid : (b - a) * (x ^ 2 - M * x + B) =
      (b - x) * (a ^ 2 - M * a + B) + (x - a) * (b ^ 2 - M * b + B) -
        (x - a) * (b - x) * (b - a) := by ring
  have hscaled : (b - a) * (x ^ 2 - M * x + B) ≤ (b - a) * 0 := by linarith
  exact (mul_le_mul_iff_right₀ hba).mp hscaled

/-- Claim4.13's exact easy-branch estimate for a zero-t class. -/
theorem easy_zero_rank_bound {k d s1 tau x i : ℕ}
    (_hk : 1 ≤ k) (_hkd : k ≤ 16 * d) (hs1 : 1 ≤ s1)
    (htau : d + s1 ≤ tau) (htaux : tau ≤ x) (hxk : x < k) (_hi : 1 ≤ i)
    (hrank : i * x + s1 * (tau + d + (s1 - 1)) < k * tau)
    (heasy : k * (s1 - 1) ≤ k * d + (s1 - 1) * (tau + d + (s1 - 1))) :
    x + i + s1 < k + tau + d := by
  let s := s1 - 1
  have hs : s + 1 = s1 := by dsimp [s]; omega
  have hsR : (s : ℝ) + 1 = s1 := by exact_mod_cast hs
  have hrankN : i * x + (s + 1) * (tau + d + s) < k * tau := by simpa only [hs] using hrank
  have hrankR : (i : ℝ) * x + ((s : ℝ) + 1) * ((tau : ℝ) + d + s) < (k : ℝ) * tau := by
    exact_mod_cast hrankN
  have heasyN : k * s ≤ k * d + s * (tau + d + s) := heasy
  have heasyR : (k : ℝ) * s ≤ (k : ℝ) * d + (s : ℝ) * ((tau : ℝ) + d + s) := by
    exact_mod_cast heasyN
  let M : ℝ := (k : ℝ) + tau - ((s : ℝ) + 1) + d
  let B : ℝ := (k : ℝ) * tau - ((s : ℝ) + 1) * ((tau : ℝ) + d + s)
  have ha : (tau : ℝ) ^ 2 - M * tau + B ≤ 0 := by
    have h1 := mul_nonneg (Nat.cast_nonneg (α := ℝ) d) (Nat.cast_nonneg (α := ℝ) tau)
    have h2 := mul_nonneg (show 0 ≤ (s : ℝ) + 1 by positivity)
      (show 0 ≤ (d : ℝ) + s by positivity)
    dsimp [M, B]
    nlinarith only [h1, h2]
  have hb : ((k : ℝ) - 1) ^ 2 - M * ((k : ℝ) - 1) + B ≤ 0 := by
    dsimp [M, B]
    nlinarith only [heasyR, Nat.cast_nonneg (α := ℝ) s]
  have hax : (tau : ℝ) ≤ x := by exact_mod_cast htaux
  have hxb : (x : ℝ) ≤ (k : ℝ) - 1 := by
    have h : (x : ℝ) + 1 ≤ k := by exact_mod_cast (show x + 1 ≤ k by omega)
    linarith
  have hqx := quadratic_nonpos_between hax hxb ha hb
  have hrankB : (i : ℝ) * x < B := by dsimp [B]; linarith
  have hxpos : 0 < (x : ℝ) := by exact_mod_cast (show 0 < x by omega)
  have hscaled : (x : ℝ) * ((x : ℝ) + i) < (x : ℝ) * M := by nlinarith only [hqx, hrankB]
  have hfinal := (mul_lt_mul_iff_right₀ hxpos).mp hscaled
  have hfinal' : (x : ℝ) + i + s1 < (k : ℝ) + tau + d := by dsimp [M] at hfinal; linarith
  exact_mod_cast hfinal'

end HadwigerConstant.Nguyen
