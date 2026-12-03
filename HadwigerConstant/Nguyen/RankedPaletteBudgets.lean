import HadwigerConstant.Nguyen.RankedPaletteRank

/-! Exact positive/zero class weights in the easy branch of Nguyen
Claim4.11. The original global sum and the actual finite classes are retained. -/

set_option autoImplicit false
namespace HadwigerConstant.Nguyen
open scoped BigOperators Classical
universe u

/-- A minimum residual part has weight smaller than k. -/
theorem residual_minimum_lt {k t x y : ℕ}
    (hx : x < k) (hy : (t + 1) * y ≤ t * k + x) : y < k := by
  have h : (t + 1) * y < (t + 1) * k := hy.trans_lt (by nlinarith only [hx])
  exact Nat.lt_of_mul_lt_mul_left h

/-- The number of positive-t classes is at most their total t-weight. -/
theorem positive_class_card_le_sum {I : Type u} [Fintype I] [DecidableEq I] (t : I → ℕ) :
    Fintype.card {i : I // t i ≠ 0} ≤ ∑ i : I, t i := by
  classical
  have hsum := Finset.sum_le_sum (fun i (_ : i ∈ (Finset.univ : Finset {i : I // t i ≠ 0})) =>
    show 1 ≤ t i.val from Nat.one_le_iff_ne_zero.mpr i.property)
  have h1 : Fintype.card {i : I // t i ≠ 0} ≤ ∑ i : {i : I // t i ≠ 0}, t i.val := by simpa using hsum
  have h2 : (∑ i : {i : I // t i ≠ 0}, t i.val) ≤ ∑ i : I, t i := by
    rw [← Finset.sum_subtype (Finset.univ.filter (fun i => t i ≠ 0)) (by simp) t]
    exact Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
  exact h1.trans h2

/-- Every positive class contributes at least t_i*T to its actual x-budget.
The remaining zero classes inherit the exact shifted global strict bound. -/
theorem zero_class_shifted_budget {I : Type u} [Fintype I] [DecidableEq I]
    (t x : I → ℕ) (T total : ℕ)
    (hlower : ∀ i, t i * T ≤ x i) (hbudget : (∑ i : I, x i) < total) :
    (∑ i : {i : I // t i = 0}, x i.val) + (∑ i : I, t i) * T < total := by
  classical
  have htzero : (∑ i ∈ (Finset.univ : Finset I).filter (fun i => t i = 0), t i) = 0 := by
    apply Finset.sum_eq_zero
    intro i hi
    exact (Finset.mem_filter.mp hi).2
  have hsplitT := Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset I) (fun i => t i = 0) t
  rw [htzero, zero_add] at hsplitT
  have hpos := Finset.sum_le_sum (fun i (_ : i ∈ (Finset.univ : Finset I).filter (fun i => ¬ t i = 0)) => hlower i)
  rw [← Finset.sum_mul, hsplitT] at hpos
  have hsplitX := Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset I) (fun i => t i = 0) x
  rw [← Finset.sum_subtype (Finset.univ.filter (fun i => t i = 0)) (by simp) x]
  omega

end HadwigerConstant.Nguyen
