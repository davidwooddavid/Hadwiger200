import HadwigerConstant.Extraction.PrefixCost

/-!
# The finite sum--integral argument for the prefix budget

This is the counting part of Lemma7.5. It chooses the last integer R
where C(R) is at most ell plus the average. If all earlier prefixes
fail, their forbidden-set sizes exceed the left-endpoint sum of the
clipped deficit. That sum bounds its integral and contradicts the total
forbidden-set budget. Only finite interval integrals are required.
-/

set_option autoImplicit false
namespace HadwigerConstant.Extraction

open MeasureTheory intervalIntegral
open scoped Classical

/-- The exact discrete-prefix argument in7.5 for a continuous monotone
loss function. The concrete C_sigma integral is proved separately. -/
theorem integral_prefix_budget (C : ℝ → ℝ) (k n : ℕ) (hk : 1 ≤ k)
    (ell avg : ℝ) (hell : 0 ≤ ell) (havg : 0 < avg)
    (hcont : Continuous C) (hmono : Monotone C) (hzero : C 0 = 0)
    (hhalf : ∀ x : ℝ, 0 ≤ x → x / 2 ≤ C x)
    (hmean : (∫ x in (0 : ℝ)..(k : ℝ), C x) = (k : ℝ) * avg)
    (b : ℕ → ℕ) (hbzero : ∀ i, n ≤ i → b i = 0)
    (hbsmall : ∀ i, b i < k) (hbudget : (∑ i ∈ Finset.range n, (b i : ℝ)) ≤ (k : ℝ) * ell) :
    ∃ j : ℕ, j ≤ n ∧ j < 2 * k ∧ (b j : ℝ) + C j ≤ ell + avg := by
  let M := ell + avg
  have hM0 : 0 ≤ M := by dsimp [M]; linarith
  by_cases heasy : (k : ℝ) - 1 ≤ M
  · refine ⟨0, Nat.zero_le _, by omega, ?_⟩
    have hb0 : (b 0 : ℝ) + 1 ≤ (k : ℝ) := by
      exact_mod_cast (show b 0 + 1 ≤ k from hbsmall 0)
    simpa only [Nat.cast_zero, hzero, add_zero] using (show (b 0 : ℝ) ≤ ell + avg by dsimp [M] at heasy; linarith)
  have hMk : M < (k : ℝ) := by linarith
  let R := Nat.findGreatest (fun r : ℕ => C (r : ℝ) ≤ M) (2 * k)
  have hRgood : C (R : ℝ) ≤ M :=
    Nat.findGreatest_spec (P := fun r : ℕ => C (r : ℝ) ≤ M) (Nat.zero_le _)
      (by simpa only [Nat.cast_zero, hzero] using hM0)
  have hRstrict : R < 2 * k := by
    have hlow := hhalf (R : ℝ) (Nat.cast_nonneg R)
    have hr : (R : ℝ) < 2 * (k : ℝ) := by linarith
    exact_mod_cast hr
  have hRnext : M < C ((R + 1 : ℕ) : ℝ) := by
    apply lt_of_not_ge
    exact Nat.findGreatest_is_greatest (P := fun r : ℕ => C (r : ℝ) ≤ M)
      (show R < R + 1 by omega) (show R + 1 ≤ 2 * k by omega)
  by_cases hnR : n ≤ R
  · refine ⟨n, le_rfl, lt_of_le_of_lt hnR hRstrict, ?_⟩
    have hnC := (hmono (show (n : ℝ) ≤ (R : ℝ) by exact_mod_cast hnR)).trans hRgood
    simpa only [hbzero n le_rfl, Nat.cast_zero, zero_add] using hnC
  have hRn : R < n := by omega
  by_contra hn
  push Not at hn
  have hpoint : ∀ i ∈ Finset.range (R + 1), (M - C i) < (b i : ℝ) := by
    intro i hi
    have hiR := Finset.mem_range.mp hi
    have h := hn i (by omega) (by omega)
    dsimp [M]
    linarith
  have hsumlt : (∑ i ∈ Finset.range (R + 1), (M - C i)) <
      ∑ i ∈ Finset.range (R + 1), (b i : ℝ) := by
    apply Finset.sum_lt_sum (fun i hi => (hpoint i hi).le)
    exact ⟨0, Finset.mem_range.mpr (by omega), hpoint 0 (Finset.mem_range.mpr (by omega))⟩
  have hsumb : (∑ i ∈ Finset.range (R + 1), (b i : ℝ)) ≤ (k : ℝ) * ell := by
    apply le_trans _ hbudget
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega))
      (fun i _ _ => Nat.cast_nonneg (b i))
  let g : ℝ → ℝ := fun x => max (M - C x) 0
  have hgcont : Continuous g := (continuous_const.sub hcont).max continuous_const
  have hganti : Antitone g := by
    intro x y hxy
    exact max_le_max (sub_le_sub_left (hmono hxy) M) le_rfl
  have hgnonneg (x : ℝ) : 0 ≤ g x := le_max_right _ _
  have hgzero (x : ℝ) (hx : ((R + 1 : ℕ) : ℝ) ≤ x) : g x = 0 := by
    apply max_eq_right
    have h := hRnext.trans_le (hmono hx)
    linarith
  have hgsum : (∑ i ∈ Finset.range (R + 1), g i) =
      ∑ i ∈ Finset.range (R + 1), (M - C i) := by
    apply Finset.sum_congr rfl
    intro i hi
    apply max_eq_left
    have hiR : i ≤ R := by have h := Finset.mem_range.mp hi; omega
    have hc := (hmono (show (i : ℝ) ≤ (R : ℝ) by exact_mod_cast hiR)).trans hRgood
    linarith
  have hsumIntegral : (∫ x in (0 : ℝ)..((R + 1 : ℕ) : ℝ), g x) ≤
      ∑ i ∈ Finset.range (R + 1), g i := by
    simpa only [zero_add] using
      (show AntitoneOn g (Set.Icc 0 (0 + ((R + 1 : ℕ) : ℝ))) from hganti.antitoneOn _).integral_le_sum
  have hcompare : (∫ x in (0 : ℝ)..(k : ℝ), M - C x) ≤
      ∫ x in (0 : ℝ)..(k : ℝ), g x := by
    apply intervalIntegral.integral_mono_on (Nat.cast_nonneg k)
      ((continuous_const.sub hcont).intervalIntegrable _ _) (hgcont.intervalIntegrable _ _)
    intro x _
    exact le_max_left _ _
  have hlong : (∫ x in (0 : ℝ)..(k : ℝ), g x) ≤
      ∫ x in (0 : ℝ)..(2 * (k : ℝ)), g x := by
    apply intervalIntegral.integral_mono_interval le_rfl (Nat.cast_nonneg k)
      (by have h := Nat.cast_nonneg (α := ℝ) k; linarith : (k : ℝ) ≤ 2 * (k : ℝ))
      (Filter.Eventually.of_forall hgnonneg) (hgcont.intervalIntegrable _ _)
  have hRend : ((R + 1 : ℕ) : ℝ) ≤ 2 * (k : ℝ) := by
    exact_mod_cast (show R + 1 ≤ 2 * k by omega)
  have htail : (∫ x in ((R + 1 : ℕ) : ℝ)..(2 * (k : ℝ)), g x) = 0 := by
    calc
      _ = ∫ _x in ((R + 1 : ℕ) : ℝ)..(2 * (k : ℝ)), (0 : ℝ) := by
        apply intervalIntegral.integral_congr
        intro x hx
        rw [Set.uIcc_of_le hRend] at hx
        exact hgzero x hx.1
      _ = 0 := by simp
  have htruncate : (∫ x in (0 : ℝ)..(2 * (k : ℝ)), g x) =
      ∫ x in (0 : ℝ)..((R + 1 : ℕ) : ℝ), g x := by
    have h := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
      (hgcont.intervalIntegrable 0 ((R + 1 : ℕ) : ℝ))
      (hgcont.intervalIntegrable ((R + 1 : ℕ) : ℝ) (2 * (k : ℝ)))
    rw [htail, add_zero] at h
    exact h.symm
  have hidentity : (∫ x in (0 : ℝ)..(k : ℝ), M - C x) = (k : ℝ) * ell := by
    rw [intervalIntegral.integral_sub intervalIntegrable_const (hcont.intervalIntegrable _ _),
      intervalIntegral.integral_const, hmean]
    simp only [sub_zero, smul_eq_mul]
    dsimp [M]
    ring
  have hle : (k : ℝ) * ell ≤ ∑ i ∈ Finset.range (R + 1), (M - C i) := by
    rw [← hidentity]
    exact hcompare.trans (hlong.trans (htruncate.trans_le (hsumIntegral.trans_eq hgsum)))
  exact not_lt_of_ge hle (hsumlt.trans_le hsumb)

end HadwigerConstant.Extraction
