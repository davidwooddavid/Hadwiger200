import HadwigerConstant.Probability.Finite

/-!
# Conditioning one independent finite block

Paper `sg:concentration` fixes a specified surviving set at a value of positive
probability. All original samples in the other copies and all fresh allocation
seeds must retain their full joint independent law. This file proves that exact
PMF-filter identity for an independent pair, whose second block can be the
entire remaining product. The conditional expectation centre is also exact.
-/

namespace HadwigerConstant.Probability

open scoped BigOperators Classical

noncomputable section

universe u v

variable {α : Type u} {β : Type v} [Fintype α] [Fintype β]

/-- The conditioning event in `sg:concentration` has exactly the specified
copy's point mass, with every other independent coordinate summed out. -/
theorem pairPMF_fst_event_mass (p : PMF α) (q : PMF β) (a₀ : α) :
    (∑ x : α × β, if x.1 = a₀ then pairPMF p q x else 0) = p a₀ := by
  rw [Fintype.sum_prod_type]
  calc
    _ = ∑ a : α, if a = a₀ then p a else 0 := by
      apply Finset.sum_congr rfl
      intro a _
      by_cases ha : a = a₀
      · simp only [ha, if_true, pairPMF_apply]
        rw [← Finset.mul_sum, sum_pmf, mul_one]
      · simp [ha]
    _ = _ := by simp

/-- Positive probability of the fixed copy supplies an actual nonempty
conditioning event in paper `sg:concentration`. -/
theorem pairPMF_fst_event_nonempty (p : PMF α) (q : PMF β) (a₀ : α) (ha : p a₀ ≠ 0) :
    ∃ x ∈ {x : α × β | x.1 = a₀}, x ∈ (pairPMF p q).support := by
  obtain ⟨b, hb⟩ := q.support_nonempty
  refine ⟨(a₀, b), rfl, ?_⟩
  apply (pairPMF p q).mem_support_iff _ |>.mpr
  exact mul_ne_zero ha ((q.mem_support_iff b).mp hb)

/-- The actual positive-probability conditional PMF in `sg:concentration`. -/
def conditionPairFirst (p : PMF α) (q : PMF β) (a₀ : α) (ha : p a₀ ≠ 0) : PMF (α × β) :=
  (pairPMF p q).filter {x | x.1 = a₀} (pairPMF_fst_event_nonempty p q a₀ ha)

/-- Fixing one independent block leaves the full point masses of the other
block unchanged, exactly as required by paper `sg:concentration`. -/
theorem conditionPairFirst_apply (p : PMF α) (q : PMF β) (a₀ : α) (ha : p a₀ ≠ 0)
    (x : α × β) : conditionPairFirst p q a₀ ha x = if x.1 = a₀ then q x.2 else 0 := by
  have hmass : (∑' y : α × β, {x : α × β | x.1 = a₀}.indicator (pairPMF p q) y) = p a₀ := by
    rw [tsum_fintype]
    exact pairPMF_fst_event_mass p q a₀
  rw [conditionPairFirst, PMF.filter_apply, hmass]
  by_cases hx : x.1 = a₀
  · simp only [Set.indicator_apply, Set.mem_setOf_eq, hx, if_true, pairPMF_apply]
    calc
      p a₀ * q x.2 * (p a₀)⁻¹ = q x.2 * p a₀ * (p a₀)⁻¹ := by ac_rfl
      _ = q x.2 := ENNReal.mul_inv_cancel_right ha (p.apply_ne_top a₀)
  · simp [hx]

/-- The conditional law in `sg:concentration` is the entire original other-block
law with the fixed first value inserted. This is equality of joint PMFs. -/
theorem conditionPairFirst_eq_map (p : PMF α) (q : PMF β) (a₀ : α) (ha : p a₀ ≠ 0) :
    conditionPairFirst p q a₀ ha = q.map (fun b => (a₀, b)) := by
  apply PMF.ext
  intro x
  rw [conditionPairFirst_apply, PMF.map_apply]
  rcases x with ⟨a, b⟩
  by_cases h : a = a₀
  · subst a
    simp
  · simp [Prod.mk.injEq, h]

/-- The centre of the conditional allocation deviation in `sg:concentration`
is the exact expectation over all other independent samples and seeds. -/
theorem expect_conditionPairFirst (p : PMF α) (q : PMF β) (a₀ : α) (ha : p a₀ ≠ 0)
    (F : α × β → ℝ) :
    expect (conditionPairFirst p q a₀ ha) F = expect q (fun b => F (a₀, b)) := by
  simp only [expect, realMass, conditionPairFirst_apply, Fintype.sum_prod_type]
  calc
    _ = ∑ a : α, if a = a₀ then (∑ b : β, (q b).toReal * F (a₀, b)) else 0 := by
      apply Finset.sum_congr rfl
      intro a _
      by_cases h : a = a₀
      · subst a
        simp
      · simp [h]
    _ = _ := by simp

end

end HadwigerConstant.Probability
