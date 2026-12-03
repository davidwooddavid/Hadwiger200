import Mathlib

/-!
# A sum bounded by an integral (used for the runs in Lemma 9)

`h(x) = A (M - x ℓ)^{-η}` with `A ≥ 0`, `ℓ > 0`, `η ≥ 2` and
`M - N ℓ > 0`.  Then `h` is non-negative and non-decreasing on `[0, N]`, so
`h(p) ≤ ∫_p^{p+1} h` for `0 ≤ p ≤ N - 1`, and
`∑_{p=0}^{N-1} h(p) ≤ ∫_0^N h = A ((M - Nℓ)^{1-η} - M^{1-η}) / ((η - 1) ℓ)`.
-/

set_option linter.unusedVariables false

namespace KtMinor45

open Finset intervalIntegral

/-- `h(x) = A (M - x ℓ)^{-η}`. -/
noncomputable def hfun (A M l : ℝ) (η : ℕ) (x : ℝ) : ℝ := A * (M - x * l) ^ (-(η : ℤ))

section

variable {A M l : ℝ} {η N : ℕ}

lemma hfun_continuousOn (hl : 0 < l) (hMN : 0 < M - N * l) :
    ContinuousOn (hfun A M l η) (Set.Icc 0 N) := by
  intro x hx
  have hpos : 0 < M - x * l := by
    have : x * l ≤ N * l := mul_le_mul_of_nonneg_right hx.2 hl.le
    linarith
  apply ContinuousAt.continuousWithinAt
  unfold hfun
  apply ContinuousAt.mul continuousAt_const
  exact ContinuousAt.zpow₀ (f := fun x => M - x * l) (by fun_prop) _ (Or.inl hpos.ne')

lemma hfun_mono (hA : 0 ≤ A) (hl : 0 < l) {x y : ℝ} (hxy : x ≤ y) (hy : 0 < M - y * l) :
    hfun A M l η x ≤ hfun A M l η y := by
  unfold hfun
  apply mul_le_mul_of_nonneg_left _ hA
  have h1 : M - y * l ≤ M - x * l := by nlinarith
  rw [zpow_neg, zpow_neg, zpow_natCast, zpow_natCast]
  exact inv_anti₀ (by positivity) (pow_le_pow_left₀ hy.le h1 η)

lemma hfun_intervalIntegrable (hl : 0 < l) (hMN : 0 < M - N * l) {a b : ℝ} (ha : 0 ≤ a)
    (hab : a ≤ b) (hb : b ≤ N) : IntervalIntegrable (hfun A M l η) MeasureTheory.volume a b := by
  apply ContinuousOn.intervalIntegrable
  apply (hfun_continuousOn (A := A) (η := η) hl hMN).mono
  rw [Set.uIcc_of_le hab]
  exact Set.Icc_subset_Icc ha hb

/-- `h(p) ≤ ∫_p^{p+1} h`, summed: `∑_{p=0}^{N-1} h(p) ≤ ∫_0^N h`. -/
theorem sum_le_integral (hA : 0 ≤ A) (hl : 0 < l) (hMN : 0 < M - N * l) :
    ∑ p ∈ range N, hfun A M l η p ≤ ∫ x in (0 : ℝ)..N, hfun A M l η x := by
  have hint : ∀ p < N, IntervalIntegrable (hfun A M l η) MeasureTheory.volume (p : ℝ)
      ((p + 1 : ℕ) : ℝ) := by
    intro p hp
    apply hfun_intervalIntegrable hl hMN (by positivity) (by push_cast; linarith)
    exact_mod_cast hp
  have hsum := sum_integral_adjacent_intervals (a := fun p : ℕ => (p : ℝ)) (μ := MeasureTheory.volume)
    (f := hfun A M l η) hint
  simp only [Nat.cast_zero] at hsum
  rw [← hsum]
  apply sum_le_sum
  intro p hp
  rw [mem_range] at hp
  have hle : (p : ℝ) ≤ ((p + 1 : ℕ) : ℝ) := by push_cast; linarith
  calc hfun A M l η p = ∫ _x in (p : ℝ)..((p + 1 : ℕ) : ℝ), hfun A M l η p := by
        rw [integral_const]; push_cast; simp
    _ ≤ ∫ x in (p : ℝ)..((p + 1 : ℕ) : ℝ), hfun A M l η x := by
        apply integral_mono_on hle intervalIntegrable_const (hint p hp)
        intro x hx
        apply hfun_mono hA hl hx.1
        have : x * l ≤ N * l := by
          apply mul_le_mul_of_nonneg_right _ hl.le
          have := hx.2; push_cast at this
          have : (p : ℝ) + 1 ≤ N := by exact_mod_cast hp
          linarith
        linarith

/-- `∫_0^N h = A ((M - Nℓ)^{1-η} - M^{1-η}) / ((η - 1) ℓ)`. -/
theorem integral_hfun (hl : 0 < l) (hη : 2 ≤ η) (hMN : 0 < M - N * l) :
    ∫ x in (0 : ℝ)..N, hfun A M l η x =
      A * ((M - N * l) ^ (1 - (η : ℤ)) - M ^ (1 - (η : ℤ))) / (((η : ℝ) - 1) * l) := by
  have hη' : (1 : ℝ) < η := by exact_mod_cast (by omega : 1 < η)
  set F : ℝ → ℝ := fun x => A / (((η : ℝ) - 1) * l) * (M - x * l) ^ (1 - (η : ℤ)) with hF
  have hderiv : ∀ x ∈ Set.uIcc (0 : ℝ) N, HasDerivAt F (hfun A M l η x) x := by
    intro x hx
    rw [Set.uIcc_of_le (by positivity)] at hx
    have hpos : 0 < M - x * l := by
      have : x * l ≤ N * l := mul_le_mul_of_nonneg_right hx.2 hl.le
      linarith
    have h1 : HasDerivAt (fun x : ℝ => M - x * l) (-l) x := by
      simpa using ((hasDerivAt_id' x).mul_const l).const_sub M
    have h2 := (hasDerivAt_zpow (1 - (η : ℤ)) (M - x * l) (Or.inl hpos.ne')).comp x h1
    have h3 := h2.const_mul (A / (((η : ℝ) - 1) * l))
    refine h3.congr_deriv ?_
    unfold hfun
    have hne : ((η : ℝ) - 1) ≠ 0 := by linarith
    have hz : (M - x * l) ^ (1 - (η : ℤ) - 1) = (M - x * l) ^ (-(η : ℤ)) := by congr 1; ring
    simp only [hz]
    push_cast
    field_simp
    ring
  rw [integral_eq_sub_of_hasDerivAt hderiv
    (hfun_intervalIntegrable hl hMN le_rfl (by positivity) le_rfl)]
  simp only [hF, zero_mul, sub_zero]
  ring

end

end KtMinor45
