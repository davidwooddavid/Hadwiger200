import HadwigerConstant.Nguyen.RankedPaletteOrder

/-! Applying the pointwise strict rank estimates to the actual lists,
then making the source's greedy choice in decreasing x order. -/

set_option autoImplicit false
namespace HadwigerConstant.Nguyen
open scoped BigOperators Classical
universe u

/-- The exact common final step of the basic and hard palette branches.
The numerical estimate is applied to each actual sorted rank. -/
theorem representatives_of_rank_estimate {I : Type u} [Fintype I] [DecidableEq I]
    (k tau d : ℕ) (x y : I → ℕ) (L : I → Finset ℕ)
    (hbudget : (∑ i : I, x i) < k * tau)
    (hlist : ∀ i, d + k + tau ≤ (L i).card + y i + 1)
    (hrank : ∀ a rank, 1 ≤ rank → rank * x a < k * tau → y a + rank < k + tau + d) :
    ∃ f : I → ℕ, Function.Injective f ∧ ∀ i, f i ∈ L i := by
  obtain ⟨n, e, hdesc⟩ := exists_descending_enumeration x
  apply distinct_representatives_in_order e L
  intro j
  have hsum := descending_rank_sum x e hdesc j
  have hnum := hrank (e j) (j.val + 1) (by omega) (hsum.trans_lt hbudget)
  have hsize := hlist (e j)
  omega

end HadwigerConstant.Nguyen
