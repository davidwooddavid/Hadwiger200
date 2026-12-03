import HadwigerConstant.Extraction.PrefixIntegral
import HadwigerConstant.Extraction.IntegralPrefixBudget

/-!
# The complete prefix budget of Lemma7.5

The integral computation and finite sum comparison give a prefix whose
next forbidden-set size plus prefix-colouring loss fits the stated
average budget. The proof works for every nonnegative finite sequence.
In particular it applies to the paper's nonincreasing sequence.
-/

set_option autoImplicit false
namespace HadwigerConstant.Extraction

/-- Paper7.5, in zero-based sequence notation. The hypotheses here are
slightly more general: nonincreasing order, the huge lower bound on h
and the upper bound k<=8h are unnecessary for this integral argument. -/
theorem prefix_budget {σ h ell : ℝ} {k n : ℕ}
    (hσ : 9 ≤ σ) (hh : 0 ≤ h) (hk : 1 ≤ k) (hkh : 3 * h / 2 ≤ (k : ℝ))
    (hell : 0 ≤ ell) (b : ℕ → ℕ) (hbzero : ∀ i, n ≤ i → b i = 0)
    (hbsmall : ∀ i < n, b i < k)
    (hbudget : (∑ i ∈ Finset.range n, (b i : ℝ)) ≤ (k : ℝ) * ell) :
    ∃ j : ℕ, j ≤ n ∧ j < 2 * k ∧
      (b j : ℝ) + prefixCost σ h j ≤ ell + prefixAverage σ h k := by
  have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
  have hb : ∀ i, b i < k := by
    intro i
    by_cases hi : i < n
    · exact hbsmall i hi
    · rw [hbzero i (by omega)]
      omega
  exact integral_prefix_budget (prefixCost σ h) k n hk ell (prefixAverage σ h k)
    hell (prefixAverage_pos hσ hh hkpos hkh) (prefixCost_continuous σ h)
    (prefixCost_monotone hσ h) (prefixCost_zero hσ hh)
    (fun x hx => prefixCost_half_bound hσ hh hx)
    (prefixCost_integral hσ hh hkpos hkh) b hbzero hb hbudget

end HadwigerConstant.Extraction
