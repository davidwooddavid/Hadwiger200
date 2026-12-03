import HadwigerConstant.Probability.PermutationMGF

/-! # The exact lower hypergeometric tail under a uniform permutation -/
set_option autoImplicit false
namespace HadwigerConstant.Probability.Hypergeometric
open scoped Classical
noncomputable section

/-- The paper's exact one-sided bound for the actual selected m-prefix.
The native uniform-subset law adapter preserves this probability and mean. -/
theorem prefix_lower_tail (N m : ℕ) (hm : m ≤ N) (hpos : 1 ≤ m)
    (A : Finset (Fin N)) (a : ℝ) (ha : 0 ≤ a) :
    ((uniformPermutation N).toOuterMeasure {σ | (count A m σ : ℝ) ≤
      expect (uniformPermutation N) (fun τ => (count A m τ : ℝ))-a}).toReal ≤
      Real.exp (-2*a^2/(m : ℝ)) :=
  lower_tail_of_sharp_mgf (uniformPermutation N) (fun σ => (count A m σ : ℝ))
    (m : ℝ) (by exact_mod_cast hpos) (prefix_mgf N m hm A) a ha

end
end HadwigerConstant.Probability.Hypergeometric
