import Mathlib

/-!
# The nonnegative excess weights in Nguyen's proof

The arXiv2206.00561v2 proof of Lemma4.1 introduces residual minus t_i k
and then asserts nonnegativity despite explicitly allowing that residual
to be smaller. We use natural subtraction, the exact nonnegative clamp.
The lemmas below prove every changed weight-budget implication used later.
The source discrepancy and its complete audit are recorded in
work/external/NGUYEN-SOURCE-AUDIT.md.
-/

namespace HadwigerConstant.Nguyen

open scoped BigOperators

/-- The rigorously nonnegative residual excess in Nguyen Section4.3. -/
def excess (k t residual : ℕ) : ℕ := residual - t * k

/-- The clamp is exactly the positive part of the signed real excess. -/
theorem excess_cast_eq_max (k t residual : ℕ) :
    (excess k t residual : ℝ) = max 0 ((residual : ℝ) - (t : ℝ) * k) := by
  by_cases h : t * k ≤ residual
  · rw [excess, Nat.cast_sub h, Nat.cast_mul]
    have hr : (t : ℝ) * k ≤ residual := by exact_mod_cast h
    exact (max_eq_right (by linarith : (0 : ℝ) ≤ residual - (t : ℝ) * k)).symm
  · have hle : residual ≤ t * k := Nat.le_of_lt (Nat.lt_of_not_ge h)
    rw [excess, Nat.sub_eq_zero_of_le hle, Nat.cast_zero]
    apply (max_eq_left _).symm
    have hr : (residual : ℝ) ≤ (t : ℝ) * k := by exact_mod_cast hle
    linarith

/-- The residual-weight equality in the source is needed only in this direction. -/
theorem residual_le_base_add_excess (k t residual : ℕ) :
    residual ≤ t * k + excess k t residual := by dsimp [excess]; omega

/-- The upper floor bound and removed-weight bound imply excess<k. -/
theorem excess_lt_k {k q t removed residual : ℕ} (hk : 1 ≤ k)
    (hremoved : q * k ≤ removed) (hupper : removed + residual < (q + t + 1) * k) :
    excess k t residual < k := by
  have hres : residual < t * k + k := by nlinarith
  dsimp [excess]
  omega

/-- Both original lower bounds together preserve the floor-plus-excess
budget even when the raw signed excess is negative. -/
theorem floor_add_excess_le_total {k q t removed residual : ℕ}
    (hremoved : q * k ≤ removed) (hlower : (q + t) * k ≤ removed + residual) :
    (q + t) * k + excess k t residual ≤ removed + residual := by
  by_cases h : t * k ≤ residual
  · have heq : excess k t residual + t * k = residual := Nat.sub_add_cancel h
    nlinarith
  · have hz : excess k t residual = 0 := by dsimp [excess]; omega
    simpa only [hz, Nat.add_zero] using hlower

/-- On the zero-part class I0, clamping changes no weight. -/
theorem excess_zero (k residual : ℕ) : excess k 0 residual = residual := by simp [excess]

/-- The minimum residual-piece bound survives the clamp repair exactly in
the direction needed for the reciprocal estimates. -/
theorem minimum_part_bound {k t residual y : ℕ} (hmin : (t + 1) * y ≤ residual) :
    (t + 1) * y ≤ t * k + excess k t residual :=
  hmin.trans (residual_le_base_add_excess k t residual)

/-- Summing the corrected local floor budgets gives Nguyen's equation(4). -/
theorem sum_excess_budget {ι : Type*} [Fintype ι]
    (k T : ℕ) (q t removed residual : ι → ℕ) (_hk : 1 ≤ k)
    (hremoved : ∀ i, q i * k ≤ removed i)
    (hlower : ∀ i, (q i + t i) * k ≤ removed i + residual i)
    (hbudget : Finset.univ.sum (fun i : ι => removed i + residual i) < k * T) :
    (∑ i : ι, excess k (t i) (residual i)) < k * (T - ∑ i : ι, (q i + t i)) := by
  have hsum := Finset.sum_le_sum (fun (i : ι) (_ : i ∈ Finset.univ) =>
    floor_add_excess_le_total (hremoved i) (hlower i))
  rw [Finset.sum_add_distrib, ← Finset.sum_mul] at hsum
  have hbase : (∑ i : ι, (q i + t i)) * k ≤ ∑ i : ι, (removed i + residual i) :=
    (Nat.le_add_right _ _).trans hsum
  have hstrict : k * (∑ i : ι, (q i + t i)) < k * T := by
    simpa only [Nat.mul_comm] using hbase.trans_lt hbudget
  have hp : (∑ i : ι, (q i + t i)) < T := by
    by_contra hn
    have hm := Nat.mul_le_mul_left k (Nat.le_of_not_gt hn)
    exact (not_le_of_gt hstrict) hm
  have hsum' : k * (∑ i : ι, (q i + t i)) +
      (∑ i : ι, excess k (t i) (residual i)) ≤ ∑ i : ι, (removed i + residual i) := by
    simpa only [Nat.mul_comm] using hsum
  rw [Nat.mul_sub_left_distrib]
  omega

/-- Claim4.12 needs this two-case comparison, rather than the stronger
intermediate product printed in the source. -/
theorem low_tprime_excess_bound {t τ d x : ℕ} (hτd : τ ≤ d)
    (hxτ : τ ≤ x) (hx : t * (τ + d) ≤ x) : (t + 1) * τ ≤ x := by
  by_cases ht : t = 0
  · simpa only [ht, Nat.zero_add, Nat.one_mul] using hxτ
  · have ht1 : 1 ≤ t := Nat.one_le_iff_ne_zero.mpr ht
    nlinarith

/-- The reduction lemma permits a negative raw signed excess. -/
theorem raw_signed_excess_example :
    2 * 10 ≤ (21 : ℕ) ∧ (7 : ℕ) * 10 ≤ 21 + 49 ∧
    21 + 49 < (7 + 1 : ℕ) * 10 ∧ (49 : ℤ) - 5 * 10 = -1 := by norm_num

end HadwigerConstant.Nguyen
