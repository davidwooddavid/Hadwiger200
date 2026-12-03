import HadwigerConstant.Probability.Finite
import Mathlib

/-!
# The actual independent colour-reservation experiment

Paper `ext2:prefix` reserves each colour independently with probability
p. This file constructs that product PMF, proves exact subset counts
and means, and proves the binomial moment-generating-function bound
used by the exact Chernoff inequalities.
-/

set_option autoImplicit false

namespace HadwigerConstant.Probability

open scoped BigOperators Classical

noncomputable section

universe u v

/-- Finite independent-coordinate expectations factor for products.
This is used for the reservation count MGF, not merely marginal laws. -/
theorem expect_productPMF_prod {ι : Type u} [Fintype ι] [DecidableEq ι]
    {A : ι → Type v} [∀ i, Fintype (A i)]
    (P : ∀ i, PMF (A i)) (F : ∀ i, A i → ℝ) :
    expect (productPMF P) (fun ω => ∏ i, F i (ω i)) = ∏ i, expect (P i) (F i) := by
  dsimp [expect]
  simp only [realMass_productPMF]
  simp_rw [← Finset.prod_mul_distrib]
  exact (Fintype.prod_sum (fun i a => realMass (P i) a * F i a)).symm

/-- An actual product coordinate has exactly its prescribed marginal expectation. -/
theorem expect_productPMF_coordinate {ι : Type u} [Fintype ι] [DecidableEq ι]
    {A : ι → Type v} [∀ i, Fintype (A i)]
    (P : ∀ i, PMF (A i)) (j : ι) (F : A j → ℝ) :
    expect (productPMF P) (fun ω => F (ω j)) = expect (P j) F := by
  have hfun : (fun ω : ∀ i, A i => F (ω j)) =
      (fun ω => ∏ i, if h : i = j then F (h ▸ ω i) else 1) := by
    funext ω
    simp
  rw [hfun]
  rw [expect_productPMF_prod P (fun i a => if h : i = j then F (h ▸ a) else 1)]
  have hpoint : ∀ i,
      expect (P i) (fun a => if h : i = j then F (h ▸ a) else 1) =
        if i = j then expect (P j) F else 1 := by
    intro i
    by_cases hi : i = j
    · subst i
      simp
    · simp [hi, expect_const]
  simp_rw [hpoint]
  simp

/-- Finite expectation commutes with the sums of indicators used in7.4. -/
theorem expect_finset_sum {Ω : Type u} [Fintype Ω] {ι : Type v}
    (P : PMF Ω) (S : Finset ι) (F : ι → Ω → ℝ) :
    expect P (fun ω => ∑ i ∈ S, F i ω) = ∑ i ∈ S, expect P (F i) := by
  simp only [expect, Finset.mul_sum]
  rw [Finset.sum_comm]

/-- A Bernoulli PMF with real parameter p in the unit interval. -/
def bernoulliPMF (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) : PMF Bool :=
  PMF.ofFintype (fun b => if b then ENNReal.ofReal p else ENNReal.ofReal (1 - p)) (by
    have hs : ENNReal.ofReal (1 - p) + ENNReal.ofReal p = 1 := by
      rw [← ENNReal.ofReal_add (by linarith) hp0]
      norm_num
    simpa [add_comm] using hs)

/-- The real point masses of the reservation Bernoulli variable. -/
theorem realMass_bernoulliPMF (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (b : Bool) :
    realMass (bernoulliPMF p hp0 hp1) b = if b then p else 1 - p := by
  cases b <;> simp [realMass, bernoulliPMF, ENNReal.toReal_ofReal, hp0, sub_nonneg.mpr hp1]

/-- The indicator of one reserved colour. -/
def trial (b : Bool) : ℝ := if b then 1 else 0

/-- The exact mean of one reservation indicator. -/
theorem expect_trial (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    expect (bernoulliPMF p hp0 hp1) trial = p := by
  simp [expect, realMass_bernoulliPMF, trial]

/-- The exact one-coordinate Bernoulli moment formula. -/
theorem expect_exp_trial (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (t : ℝ) :
    expect (bernoulliPMF p hp0 hp1) (fun b => Real.exp (t * trial b)) =
      1 + p * (Real.exp t - 1) := by
  simp [expect, realMass_bernoulliPMF, trial]
  ring

/-- The joint independent reservation law used in7.4. -/
def reservationPMF {ι : Type u} [Fintype ι] (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    PMF (ι → Bool) := productPMF (fun _ => bernoulliPMF p hp0 hp1)

/-- Number of reserved elements of a specified finite list, as a real random variable. -/
def selectionCount {ι : Type u} [DecidableEq ι] (S : Finset ι) (ω : ι → Bool) : ℝ :=
  ((S.filter (fun i => ω i = true)).card : ℝ)

/-- Counts are exactly sums of the reserved-colour indicators. -/
theorem selectionCount_eq_sum {ι : Type u} [DecidableEq ι] (S : Finset ι) (ω : ι → Bool) :
    selectionCount S ω = ∑ i ∈ S, trial (ω i) := by
  simpa only [selectionCount, trial] using
    (Finset.sum_boole (R := ℝ) (fun i => ω i = true) S).symm

/-- The actual mean of a reserved-list count is p times its list size. -/
theorem expect_selectionCount {ι : Type u} [Fintype ι] [DecidableEq ι]
    (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (S : Finset ι) :
    expect (reservationPMF (ι := ι) p hp0 hp1) (selectionCount S) = p * S.card := by
  have hfun : selectionCount S = (fun ω => ∑ i ∈ S, trial (ω i)) := by
    funext ω
    exact selectionCount_eq_sum S ω
  rw [hfun, expect_finset_sum]
  unfold reservationPMF
  simp_rw [expect_productPMF_coordinate, expect_trial]
  simp [mul_comm]

/-- The exact count MGF under the actual independent reservation law. -/
theorem expect_exp_selectionCount {ι : Type u} [Fintype ι] [DecidableEq ι]
    (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (S : Finset ι) (t : ℝ) :
    expect (reservationPMF (ι := ι) p hp0 hp1) (fun ω => Real.exp (t * selectionCount S ω)) =
      (1 + p * (Real.exp t - 1)) ^ S.card := by
  have hfun : (fun ω : ι → Bool => Real.exp (t * selectionCount S ω)) =
      (fun ω => ∏ i, if i ∈ S then Real.exp (t * trial (ω i)) else 1) := by
    funext ω
    rw [selectionCount_eq_sum, Finset.mul_sum, Real.exp_sum]
    exact (Finset.prod_ite_mem_eq S (fun i => Real.exp (t * trial (ω i)))).symm
  rw [hfun]
  unfold reservationPMF
  trans ∏ i : ι, expect (bernoulliPMF p hp0 hp1)
    (fun b => if i ∈ S then Real.exp (t * trial b) else 1)
  · exact expect_productPMF_prod (fun _ : ι => bernoulliPMF p hp0 hp1)
      (fun i b => if i ∈ S then Real.exp (t * trial b) else 1)
  · have hpoint : ∀ i : ι,
        expect (bernoulliPMF p hp0 hp1) (fun b => if i ∈ S then Real.exp (t * trial b) else 1) =
          if i ∈ S then 1 + p * (Real.exp t - 1) else 1 := by
      intro i
      by_cases hi : i ∈ S
      · simpa only [if_pos hi] using expect_exp_trial p hp0 hp1 t
      · simp only [if_neg hi, expect_const]
    simp_rw [hpoint]
    rw [Finset.prod_ite_mem_eq]
    simp

/-- The Poisson MGF bound for the actual binomial reservation count.
The parameter is the exact mean p times the list size. -/
theorem expect_exp_selectionCount_le {ι : Type u} [Fintype ι] [DecidableEq ι]
    (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (S : Finset ι) (t : ℝ) :
    expect (reservationPMF (ι := ι) p hp0 hp1) (fun ω => Real.exp (t * selectionCount S ω)) ≤
      Real.exp ((p * S.card) * (Real.exp t - 1)) := by
  rw [expect_exp_selectionCount]
  have hbase : 0 ≤ 1 + p * (Real.exp t - 1) := by
    have hpExp : 0 ≤ p * Real.exp t := mul_nonneg hp0 (Real.exp_pos t).le
    linarith
  have hle : 1 + p * (Real.exp t - 1) ≤ Real.exp (p * (Real.exp t - 1)) := by
    linarith [Real.add_one_le_exp (p * (Real.exp t - 1))]
  calc
    _ ≤ Real.exp (p * (Real.exp t - 1)) ^ S.card := pow_le_pow_left₀ hbase hle _
    _ = Real.exp ((S.card : ℝ) * (p * (Real.exp t - 1))) := (Real.exp_nat_mul _ _).symm
    _ = _ := congrArg Real.exp (by ring)

end
end HadwigerConstant.Probability
