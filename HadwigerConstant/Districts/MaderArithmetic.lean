import HadwigerConstant.Arithmetic.DistrictParameters

/-!
# The exact density function in Mader extraction, manuscript Lemma 8.1

These elementary real inequalities accompany the actual minimum-order
induced-subgraph construction. The function is the same retainedDensity
already used by the exact district and junction numerical certificates.
-/

set_option autoImplicit false
namespace HadwigerConstant.Districts.Mader

open Arithmetic.DistrictParameters

noncomputable abbrev psi (μ k : ℝ) : ℝ := retainedDensity μ k

lemma radicand_nonneg {μ k : ℝ} (hk : 0 ≤ k) (hμ : 2 * k ≤ μ) :
    0 ≤ μ ^ 2 - 2 * μ * k := by
  have hμ0 : 0 ≤ μ := by linarith
  nlinarith [mul_nonneg hμ0 (sub_nonneg.mpr hμ)]

lemma psi_le {μ k : ℝ} (hk : 0 ≤ k) (hμ : 2 * k ≤ μ) : psi μ k ≤ μ := by
  have hμ0 : 0 ≤ μ := by linarith
  have hs := Real.sq_sqrt (radicand_nonneg hk hμ)
  have hn := Real.sqrt_nonneg (μ ^ 2 - 2 * μ * k)
  dsimp [psi, retainedDensity]
  nlinarith [mul_nonneg hμ0 hk]

lemma sub_le_psi {μ k : ℝ} (hk : 0 ≤ k) (hμ : 2 * k ≤ μ) : μ - k ≤ psi μ k := by
  have hs := Real.sq_sqrt (radicand_nonneg hk hμ)
  have hn := Real.sqrt_nonneg (μ ^ 2 - 2 * μ * k)
  have hprod := mul_nonneg hk (sub_nonneg.mpr hμ)
  dsimp [psi, retainedDensity]
  nlinarith

lemma psi_strict_upper {μ k : ℝ} (hk : 0 < k) (hμ : 2 * k ≤ μ) : psi μ k < μ := by
  have hμ0 : 0 < μ := by linarith
  have hs := Real.sq_sqrt (radicand_nonneg hk.le hμ)
  have hn := Real.sqrt_nonneg (μ ^ 2 - 2 * μ * k)
  have hprod := mul_pos hμ0 hk
  dsimp [psi, retainedDensity]
  nlinarith

lemma psi_pos {μ k : ℝ} (hk : 0 < k) (hμ : 2 * k ≤ μ) : 0 < psi μ k := by
  have h := sub_le_psi hk.le hμ
  linarith

lemma psi_monotone_density {μ ν k : ℝ} (hk : 0 ≤ k) (hμ : 2 * k ≤ μ) (hμν : μ ≤ ν) :
    psi μ k ≤ psi ν k := by
  have hdiff := mul_nonneg (sub_nonneg.mpr hμν) (show 0 ≤ ν + μ - 2 * k by linarith)
  have hrad : μ ^ 2 - 2 * μ * k ≤ ν ^ 2 - 2 * ν * k := by nlinarith
  have hs := Real.sqrt_le_sqrt hrad
  dsimp [psi, retainedDensity]
  linarith

lemma psi_antitone_connectivity {μ k l : ℝ} (hk : 0 ≤ k) (hkl : k ≤ l) (hμ : 2 * l ≤ μ) :
    psi μ l ≤ psi μ k := by
  have hμ0 : 0 ≤ μ := by linarith
  have hrad : μ ^ 2 - 2 * μ * l ≤ μ ^ 2 - 2 * μ * k := by
    nlinarith [mul_nonneg hμ0 (sub_nonneg.mpr hkl)]
  have hs := Real.sqrt_le_sqrt hrad
  dsimp [psi, retainedDensity]
  linarith

/-- The larger-root argument in the last paragraph of Lemma dist:mader. -/
theorem extraction_density_bound {μ k n e : ℝ} (hk : 0 < k) (hμ : 2 * k ≤ μ)
    (hn : 2 * k < n) (hedges : μ * (n - k) < e) (hcomplete : e ≤ n * (n - 1) / 2) :
    psi μ k < e / n := by
  have hμ0 : 0 < μ := by linarith
  have hn0 : 0 < n := by linarith
  let s := Real.sqrt (μ ^ 2 - 2 * μ * k)
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hs : s ^ 2 = μ ^ 2 - 2 * μ * k := Real.sq_sqrt (radicand_nonneg hk.le hμ)
  have hsmall : μ - s ≤ 2 * k := by
    have h := sub_le_psi hk.le hμ
    change μ - k ≤ (μ + s) / 2 at h
    linarith
  have hfirst : 0 < n - (μ - s) := by linarith
  have hquad : 0 < n ^ 2 - 2 * μ * n + 2 * μ * k := by nlinarith
  have hfactor : (n - (μ - s)) * (n - (μ + s)) = n ^ 2 - 2 * μ * n + 2 * μ * k := by
    nlinarith [hs]
  have hlarge : μ + s < n := by
    by_contra h
    have hp := mul_nonpos_of_nonneg_of_nonpos hfirst.le (show n - (μ + s) ≤ 0 by linarith)
    rw [hfactor] at hp
    linarith
  have hpsi : psi μ k = (μ + s) / 2 := rfl
  have hroot : μ * k = 2 * psi μ k * (μ - psi μ k) := by rw [hpsi]; nlinarith [hs]
  have hprod := mul_pos (sub_pos.mpr (psi_strict_upper hk hμ))
    (show 0 < n - 2 * psi μ k by rw [hpsi]; linarith)
  apply (lt_div_iff₀ hn0).mpr
  nlinarith

end HadwigerConstant.Districts.Mader
