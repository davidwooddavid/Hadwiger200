import HadwigerConstant.Probability.FiniteEvents

/-!
# Finite families of bad events

These elementary finite-law tools turn the concentration bounds in paper
`sg:localisation` into an actual positive-probability outcome. They preserve
the full original PMF and never replace a probability-one event by an
unsupported sample value.
-/

namespace HadwigerConstant.Probability

open scoped BigOperators Classical

noncomputable section

universe u v

/-- Finite expectation commutes with a finite indexed sum. -/
theorem expect_fintype_sum {α : Type u} [Fintype α] {ι : Type v} [Fintype ι]
    (p : PMF α) (F : ι → α → ℝ) :
    expect p (fun a => ∑ i, F i a) = ∑ i, expect p (F i) := by
  simp only [expect, Finset.mul_sum]
  exact Finset.sum_comm

/-- The actual real probability of a finite union is bounded by the sum
of its actual real event probabilities. -/
theorem finite_union_probability_le {α : Type u} [Fintype α] {ι : Type v} [Fintype ι]
    (p : PMF α) (S : ι → Set α) :
    (p.toOuterMeasure (⋃ i, S i)).toReal ≤ ∑ i, (p.toOuterMeasure (S i)).toReal := by
  rw [← expect_indicator]
  calc
    _ ≤ expect p (fun a => ∑ i, if a ∈ S i then (1 : ℝ) else 0) := by
      apply expect_mono
      intro a
      by_cases ha : a ∈ ⋃ i, S i
      · obtain ⟨i, hi⟩ := Set.mem_iUnion.mp ha
        rw [if_pos ha]
        have hsingle := Finset.single_le_sum (f := fun i => if a ∈ S i then (1 : ℝ) else 0)
          (fun i _ => by split_ifs <;> norm_num) (Finset.mem_univ i)
        simpa only [if_pos hi] using hsingle
      · rw [if_neg ha]
        exact Finset.sum_nonneg (fun i _ => by split_ifs <;> norm_num)
    _ = _ := by rw [expect_fintype_sum]; simp_rw [expect_indicator]

/-- A finite union bound strictly below one supplies an actual support
outcome satisfying every required property. -/
theorem exists_support_forall_of_sum_failure_lt_one
    {α : Type u} [Fintype α] {ι : Type v} [Fintype ι]
    (p : PMF α) (P : ι → α → Prop)
    (h : (∑ i, (p.toOuterMeasure {a | ¬ P i a}).toReal) < 1) :
    ∃ a ∈ p.support, ∀ i, P i a := by
  by_contra hn
  have hcover : p.support ⊆ ⋃ i, {a | ¬ P i a} := by
    intro a ha
    have hnot : ¬ ∀ i, P i a := fun hall => hn ⟨a, ha, hall⟩
    obtain ⟨i, hi⟩ := not_forall.mp hnot
    exact Set.mem_iUnion.mpr ⟨i, hi⟩
  have hone := (p.toOuterMeasure_apply_eq_one_iff _).mpr hcover
  have hbound := finite_union_probability_le p (fun i => {a | ¬ P i a})
  rw [hone] at hbound
  rw [ENNReal.toReal_one] at hbound
  exact (not_le_of_gt h) hbound

/-- An upper-mean bound converts an absolute centred tail into the one-sided
strict upper bound used for separators and leaves in `sg:localisation`. -/
theorem upper_tail_le_centered_tail {α : Type u} [Fintype α]
    (p : PMF α) (F : α → ℝ) (a s : ℝ) (hmean : expect p F ≤ a) :
    (p.toOuterMeasure {x | ¬ F x < a + s}).toReal ≤
      (p.toOuterMeasure {x | s ≤ |F x - expect p F|}).toReal := by
  rw [← expect_indicator, ← expect_indicator]
  apply expect_mono
  intro x
  simp only [Set.mem_setOf_eq]
  by_cases hx : F x < a + s
  · simp only [hx, not_true_eq_false, if_false]
    positivity
  · have htail : s ≤ |F x - expect p F| := by
      have habs := le_abs_self (F x - expect p F)
      linarith
    simp only [hx, not_false_eq_true, if_true, htail]
    exact le_rfl

end

end HadwigerConstant.Probability
