import HadwigerConstant.Probability.IIDExchangeability
import HadwigerConstant.Probability.ProductSplit

/-!
# The exact reciprocal allocation identity

For independent Bernoulli containing-copy indicators, uniform allocation
retains a specified present copy with mean E[1/(M+1)]. Exchangeability and
the exact probability that no copy is present prove the same binomial
identity used in paper sg:private, without approximating its constant.
-/

namespace HadwigerConstant.Probability
open scoped BigOperators Classical
noncomputable section
universe u
variable {I : Type u} [Fintype I] [DecidableEq I]

def successCount (a : I → Bool) : ℕ := (Finset.univ.filter (fun i => a i = true)).card
def bernoulliShare (a : I → Bool) (i : I) : ℝ := trial (a i) / (successCount a : ℝ)

theorem successCount_eq_sum (a : I → Bool) :
    (successCount a : ℝ) = ∑ i : I, trial (a i) :=
  selectionCount_eq_sum Finset.univ a

theorem successCount_reindex (a : I → Bool) (e : I ≃ I) : successCount (a ∘ e) = successCount a := by
  have h : (successCount (a ∘ e) : ℝ) = successCount a := by
    rw [successCount_eq_sum, successCount_eq_sum]
    exact Equiv.sum_comp e (fun i => trial (a i))
  exact_mod_cast h

/-- Every nonempty containing-copy set receives exactly total weight one. -/
theorem sum_bernoulliShare (a : I → Bool) :
    (∑ i : I, bernoulliShare a i) = if successCount a = 0 then 0 else 1 := by
  simp only [bernoulliShare, ← Finset.sum_div, ← successCount_eq_sum]
  split_ifs with h
  · simp [h]
  · exact div_self (by exact_mod_cast h)

/-- The exact probability of no success is the product of the actual
failure probabilities, with full independent joint law retained. -/
theorem expect_no_success (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    expect (reservationPMF (ι := I) p hp0 hp1)
      (fun a => if successCount a = 0 then 1 else 0) = (1 - p) ^ Fintype.card I := by
  have hfun : (fun a : I → Bool => if successCount a = 0 then (1 : ℝ) else 0) =
      (fun a => ∏ i : I, if a i = true then (0 : ℝ) else 1) := by
    funext a
    by_cases h : successCount a = 0
    · rw [if_pos h]
      symm
      apply Finset.prod_eq_one
      intro i _
      have hnot : a i ≠ true := by
        intro hi
        have hmem : i ∈ Finset.univ.filter (fun i => a i = true) := by simp [hi]
        have hpos := Finset.card_pos.mpr ⟨i, hmem⟩
        change 0 < successCount a at hpos
        omega
      simp [hnot]
    · rw [if_neg h]
      symm
      have hnonempty : (Finset.univ.filter (fun i => a i = true)).Nonempty :=
        Finset.card_pos.mp (by change 0 < successCount a; omega)
      obtain ⟨i, hi⟩ := hnonempty
      exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [(Finset.mem_filter.mp hi).2])
  rw [hfun]
  unfold reservationPMF
  rw [expect_productPMF_prod (fun _ : I => bernoulliPMF p hp0 hp1)
    (fun _ b => if b = true then (0 : ℝ) else 1)]
  have hpoint : expect (bernoulliPMF p hp0 hp1) (fun b => if b = true then (0 : ℝ) else 1) = 1 - p := by
    simp [expect, realMass_bernoulliPMF]
  simp only [hpoint, Finset.prod_const, Finset.card_univ]

/-- All copy shares have exactly the same expectation under the actual
identical independent containing-copy laws. -/
theorem expect_bernoulliShare_eq (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (i j : I) :
    expect (reservationPMF (ι := I) p hp0 hp1) (fun a => bernoulliShare a i) =
      expect (reservationPMF (ι := I) p hp0 hp1) (fun a => bernoulliShare a j) := by
  have h := expect_iid_reindex (bernoulliPMF p hp0 hp1) (Equiv.swap i j)
    (fun a => bernoulliShare a i)
  have hfun : (fun a : I → Bool => bernoulliShare (a ∘ Equiv.swap i j) i) =
      (fun a => bernoulliShare a j) := by
    funext a
    simp only [bernoulliShare, successCount_reindex, Function.comp_apply, Equiv.swap_apply_left]
  rw [hfun] at h
  exact h.symm

/-- Summing actual exchangeable shares gives the exact allocation numerator. -/
theorem card_mul_expect_bernoulliShare (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (i : I) :
    (Fintype.card I : ℝ) * expect (reservationPMF (ι := I) p hp0 hp1)
      (fun a => bernoulliShare a i) = 1 - (1 - p) ^ Fintype.card I := by
  have hsum := expect_finset_sum (reservationPMF (ι := I) p hp0 hp1) Finset.univ
    (fun j a => bernoulliShare a j)
  have hfun : (fun a : I → Bool => ∑ j, bernoulliShare a j) =
      (fun a => 1 - (if successCount a = 0 then (1 : ℝ) else 0)) := by
    funext a
    rw [sum_bernoulliShare]
    split_ifs <;> norm_num
  rw [hfun, expect_sub, expect_const, expect_no_success] at hsum
  have hpoint (j : I) : expect (reservationPMF (ι := I) p hp0 hp1)
      (fun a => bernoulliShare a j) = expect (reservationPMF (ι := I) p hp0 hp1)
      (fun a => bernoulliShare a i) := expect_bernoulliShare_eq p hp0 hp1 j i
  simp_rw [hpoint] at hsum
  simpa only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] using hsum.symm

end
end HadwigerConstant.Probability
