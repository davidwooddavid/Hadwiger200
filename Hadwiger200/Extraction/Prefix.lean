import Mathlib

/-!
# The constrained-prefix index in list-colouring extraction

This file proves the numerical prefix choice in the proof of
`del:template` (7.1), used by the basic extraction Lemma7.2.
The integer `c = ceil(k/2)-1` is represented exactly on naturals.
-/

set_option autoImplicit false

namespace HadwigerConstant.Extraction

/-- The prefix slack `c` in Lemma `del:template` (7.1). -/
def prefixSlack (k : ℕ) : ℕ := (k + 1) / 2 - 1

/-- The extraction loss `lambda_ext` in Lemmas7.1–7.2. -/
def templateLoss (k : ℕ) : ℕ := 2 * k + prefixSlack k

/-- The exact half-ceiling inequality used in the prefix contradiction. -/
theorem twice_slack_succ_ge (k : ℕ) (_hk : 1 ≤ k) : k ≤ 2 * (prefixSlack k + 1) := by
  dsimp [prefixSlack]
  omega

/-- The slack is smaller than the positive connectivity parameter. -/
theorem prefixSlack_lt (k : ℕ) (hk : 1 ≤ k) : prefixSlack k < k := by
  dsimp [prefixSlack]
  omega

/-- The triangular lower bound in the prefix contradiction, without
natural division. The terms are `r+1,r,...,1`. -/
theorem twice_reverse_triangle (r : ℕ) :
    2 * (∑ i ∈ Finset.range (r + 1), (r + 1 - i)) = (r + 1) * (r + 2) := by
  have hreflect := Finset.sum_range_reflect (fun i : ℕ => i + 1) (r + 1)
  have heq : (∑ i ∈ Finset.range (r + 1), (r + 1 - i)) =
      ∑ i ∈ Finset.range (r + 1), (i + 1) := by
    calc
      _ = ∑ i ∈ Finset.range (r + 1), ((r + 1 - 1 - i) + 1) := by
        apply Finset.sum_congr rfl
        intro i hi
        have h := Finset.mem_range.mp hi
        omega
      _ = _ := hreflect
  have hgauss := Finset.sum_range_id_mul_two (r + 1)
  simp only [Nat.add_sub_cancel] at hgauss
  rw [heq, Finset.sum_add_distrib]
  simp only [Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one]
  nlinarith

/-- The strict triangular inequality in Lemma7.1. The square comparison
is exactly the paper's `(ell-k/2)^2>=0` calculation. -/
theorem triangle_strict (k ell : ℕ) (hk : 1 ≤ k) :
    2 * k * ell < (ell + prefixSlack k + 1) * (ell + prefixSlack k + 2) := by
  have hhalf : (k : ℝ) / 2 ≤ (prefixSlack k : ℝ) + 1 := by
    have h : (k : ℝ) ≤ 2 * ((prefixSlack k : ℝ) + 1) := by
      exact_mod_cast twice_slack_succ_ge k hk
    linarith
  have hsquare : ((ell : ℝ) + (k : ℝ) / 2) ^ 2 ≤
      ((ell : ℝ) + (prefixSlack k : ℝ) + 1) ^ 2 := by
    have hsum : (ell : ℝ) + (k : ℝ) / 2 ≤ (ell : ℝ) + (prefixSlack k : ℝ) + 1 := by linarith
    have hproduct := mul_nonneg (sub_nonneg.mpr hsum)
      (by positivity : 0 ≤ ((ell : ℝ) + (prefixSlack k : ℝ) + 1) + ((ell : ℝ) + (k : ℝ) / 2))
    nlinarith
  have hamgm : 2 * (k : ℝ) * ell ≤ ((ell : ℝ) + (k : ℝ) / 2) ^ 2 := by
    nlinarith [sq_nonneg ((ell : ℝ) - (k : ℝ) / 2)]
  have hpositive : 0 < (ell : ℝ) + (prefixSlack k : ℝ) + 1 := by positivity
  have hstrict : 2 * (k : ℝ) * ell <
      ((ell : ℝ) + (prefixSlack k : ℝ) + 1) *
        ((ell : ℝ) + (prefixSlack k : ℝ) + 2) := by nlinarith
  exact_mod_cast hstrict

/-- The prefix-index choice in Lemma `del:template`. The sequence is
zero beyond the actual list length. Its later monotonicity is needed
only when applying the resulting bound to the uncoloured suffix. -/
theorem exists_prefix_index (k ell n : ℕ) (hk : 1 ≤ k) (b : ℕ → ℕ)
    (hbound : ∀ i, b i < k) (hzero : ∀ i, n ≤ i → b i = 0)
    (hbudget : (∑ i ∈ Finset.range n, b i) ≤ k * ell) :
    ∃ j, j ≤ n ∧ j ≤ ell + prefixSlack k ∧ b j + j ≤ ell + prefixSlack k := by
  let r := ell + prefixSlack k
  by_cases hn : n ≤ r
  · exact ⟨n, le_rfl, hn, by rw [hzero n le_rfl]; omega⟩
  by_cases hr : k - 1 ≤ r
  · exact ⟨0, by omega, by omega, by have h := hbound 0; omega⟩
  by_contra hno
  push Not at hno
  have hlower (i : ℕ) (hi : i ∈ Finset.range (r + 1)) : r + 1 - i ≤ b i := by
    have hil := Finset.mem_range.mp hi
    have hbad := hno i (by omega) (by omega)
    omega
  have hsumlower : (∑ i ∈ Finset.range (r + 1), (r + 1 - i)) ≤
      ∑ i ∈ Finset.range (r + 1), b i :=
    Finset.sum_le_sum fun i hi => hlower i hi
  have hsub : Finset.range (r + 1) ⊆ Finset.range n := Finset.range_mono (by omega)
  have hsum : (∑ i ∈ Finset.range (r + 1), b i) ≤ k * ell :=
    (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun i _ _ => Nat.zero_le (b i))).trans hbudget
  have htri := twice_reverse_triangle r
  have hstrict : 2 * k * ell < (r + 1) * (r + 2) := triangle_strict k ell hk
  nlinarith

/-- The loss formula of Lemma7.2, with the ceiling represented by
natural division and subtraction justified by positive `k`. -/
theorem templateLoss_eq_ceiling (k : ℕ) (hk : 1 ≤ k) :
    templateLoss k = 2 * k + (k + 1) / 2 - 1 := by
  dsimp [templateLoss, prefixSlack]
  omega

/-- The strict `lambda_ext < 5k/2` bound in Lemma7.2, without division. -/
theorem twice_templateLoss_lt_five (k : ℕ) (hk : 1 ≤ k) : 2 * templateLoss k < 5 * k := by
  dsimp [templateLoss, prefixSlack]
  omega

/-- Exact integer arithmetic when Lemma7.2 sets
`m=chi_l(G)-lambda_ext-1` under `chi_l(G)>=4k`. -/
theorem extraction_parameters (k r : ℕ) (hk : 1 ≤ k) (hr : 4 * k ≤ r) :
    let m := r - templateLoss k - 1
    m + templateLoss k = r - 1 ∧ m + 1 = r - templateLoss k ∧
      2 * k - 1 - prefixSlack k ≤ m ∧ 4 * k - 1 ≤ m + templateLoss k := by
  have hc := prefixSlack_lt k hk
  dsimp [templateLoss]
  omega

/-- Real interpretation of the strict loss in Lemma7.2. No natural
subtraction is silently identified with real subtraction. -/
theorem extraction_strict_loss (k r : ℕ) (hk : 1 ≤ k) (hr : 4 * k ≤ r) :
    (r : ℝ) - 5 * (k : ℝ) / 2 < ((r - templateLoss k : ℕ) : ℝ) := by
  have hc := prefixSlack_lt k hk
  have hle : templateLoss k ≤ r := by dsimp [templateLoss]; omega
  have hlt : 2 * (templateLoss k : ℝ) < 5 * (k : ℝ) := by
    exact_mod_cast twice_templateLoss_lt_five k hk
  rw [Nat.cast_sub hle]
  linarith

end HadwigerConstant.Extraction
