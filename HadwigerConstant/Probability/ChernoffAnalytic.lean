import Mathlib

/-!
# Analytic bounds for the exact binomial Chernoff constants

Paper `pre:chernoff` uses the lower-tail denominator2mu and the
upper-tail denominator2(mu+a/3). The exponential remainder bounds
below prove these constants by differentiation, without numerical or
asymptotic estimates.
-/

set_option autoImplicit false

namespace HadwigerConstant.Probability

/-- Integrating a nonnegative derivative on the nonnegative half-line
preserves nonnegativity from zero. Used for the Chernoff remainders. -/
theorem nonneg_of_deriv_nonneg_on_Ici (f f' : ℝ → ℝ)
    (hf : ∀ x, HasDerivAt f (f' x) x) (hf0 : 0 ≤ f 0)
    (hderiv : ∀ x, 0 ≤ x → 0 ≤ f' x) {x : ℝ} (hx : 0 ≤ x) : 0 ≤ f x := by
  have hmono : MonotoneOn f (Set.Ici 0) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici (0 : ℝ))
    · exact fun y _ => (hf y).continuousAt.continuousWithinAt
    · intro y _
      exact (hf y).hasDerivWithinAt
    · intro y hy
      exact hderiv y (interior_subset hy)
  exact hf0.trans (hmono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hx) hx)

/-- The nonpositive exponential remainder used for the lower binomial tail. -/
theorem exp_sub_one_sub_le_half_sq {t : ℝ} (ht : t ≤ 0) :
    Real.exp t - 1 - t ≤ t ^ 2 / 2 := by
  let f (x : ℝ) := 1 - x + x ^ 2 / 2 - Real.exp (-x)
  let f' (x : ℝ) := -1 + x + Real.exp (-x)
  let f'' (x : ℝ) := 1 - Real.exp (-x)
  have hd' : ∀ x, HasDerivAt f' (f'' x) x := by
    intro x
    dsimp [f', f'']
    convert ((hasDerivAt_const x (-1)).add (hasDerivAt_id x)).add
      ((Real.hasDerivAt_exp (-x)).comp x (hasDerivAt_id x).neg) using 1
    · rfl
    · rfl
    · rfl
    · ring
  have hnonneg' : ∀ x, 0 ≤ x → 0 ≤ f' x := by
    intro x hx
    apply nonneg_of_deriv_nonneg_on_Ici f' f'' hd' (by norm_num [f']) ?_ hx
    intro y hy
    dsimp [f'']
    have hExp : Real.exp (-y) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    linarith
  have hd : ∀ x, HasDerivAt f (f' x) x := by
    intro x
    dsimp [f, f']
    convert (((hasDerivAt_const x 1).sub (hasDerivAt_id x)).add
      (((hasDerivAt_id x).pow 2).div_const 2)).sub
      ((Real.hasDerivAt_exp (-x)).comp x (hasDerivAt_id x).neg) using 1
    · rfl
    · rfl
    · rfl
    · dsimp
      ring
  have h := nonneg_of_deriv_nonneg_on_Ici f f' hd (by norm_num [f]) hnonneg'
    (show 0 ≤ -t by linarith)
  dsimp [f] at h
  simp only [neg_neg] at h
  nlinarith

/-- A polynomial form of the Bernstein exponential remainder. Its
third derivative is `t*exp(t)/3`, so successive derivatives are nonnegative. -/
theorem bernstein_remainder_nonneg {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ 1 + 2 * t / 3 + t ^ 2 / 6 - (1 - t / 3) * Real.exp t := by
  let f (x : ℝ) := 1 + 2 * x / 3 + x ^ 2 / 6 - (1 - x / 3) * Real.exp x
  let f' (x : ℝ) := 2 / 3 + x / 3 - (2 / 3 - x / 3) * Real.exp x
  let f'' (x : ℝ) := 1 / 3 - (1 / 3 - x / 3) * Real.exp x
  let f''' (x : ℝ) := x / 3 * Real.exp x
  have hd'' : ∀ x, HasDerivAt f'' (f''' x) x := by
    intro x
    dsimp [f'', f''']
    convert (hasDerivAt_const x (1 / 3)).sub
      (((hasDerivAt_const x (1 / 3)).sub ((hasDerivAt_id x).div_const 3)).mul
        (Real.hasDerivAt_exp x)) using 1
    · rfl
    · rfl
    · rfl
    · dsimp
      ring
  have hnonneg'' : ∀ x, 0 ≤ x → 0 ≤ f'' x := by
    intro x hx
    apply nonneg_of_deriv_nonneg_on_Ici f'' f''' hd'' (by norm_num [f'']) ?_ hx
    intro y hy
    dsimp [f''']
    positivity
  have hd' : ∀ x, HasDerivAt f' (f'' x) x := by
    intro x
    dsimp [f', f'']
    convert ((hasDerivAt_const x (2 / 3)).add ((hasDerivAt_id x).div_const 3)).sub
      (((hasDerivAt_const x (2 / 3)).sub ((hasDerivAt_id x).div_const 3)).mul
        (Real.hasDerivAt_exp x)) using 1
    · rfl
    · rfl
    · rfl
    · dsimp
      ring
  have hnonneg' : ∀ x, 0 ≤ x → 0 ≤ f' x := by
    intro x hx
    exact nonneg_of_deriv_nonneg_on_Ici f' f'' hd' (by norm_num [f']) hnonneg'' hx
  have hd : ∀ x, HasDerivAt f (f' x) x := by
    intro x
    dsimp [f, f']
    convert (((hasDerivAt_const x 1).add (((hasDerivAt_id x).const_mul 2).div_const 3)).add
      (((hasDerivAt_id x).pow 2).div_const 6)).sub
      (((hasDerivAt_const x 1).sub ((hasDerivAt_id x).div_const 3)).mul
        (Real.hasDerivAt_exp x)) using 1
    · rfl
    · rfl
    · rfl
    · dsimp
      ring
  exact nonneg_of_deriv_nonneg_on_Ici f f' hd (by norm_num [f]) hnonneg' ht

/-- The exponential remainder giving exactly `mu+a/3` in the upper tail. -/
theorem exp_sub_one_sub_le_bernstein {t : ℝ} (ht : 0 ≤ t) (ht3 : t < 3) :
    Real.exp t - 1 - t ≤ t ^ 2 / (2 * (1 - t / 3)) := by
  have h := bernstein_remainder_nonneg ht
  have hden : 0 < 2 * (1 - t / 3) := by linarith
  apply (le_div_iff₀ hden).mpr
  nlinarith

end HadwigerConstant.Probability
