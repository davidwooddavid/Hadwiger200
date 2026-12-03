import HadwigerConstant.Probability.BernoulliProduct
import HadwigerConstant.Probability.BernoulliObservation

/-! # Exact finite first-moment selection and counts of actual bad events -/

namespace HadwigerConstant.Probability
open scoped BigOperators Classical
noncomputable section
universe u v
variable {Ω : Type u} [Fintype Ω]

lemma expect_filter_card {I : Type v} [DecidableEq I] (p : PMF Ω) (S : Finset I)
    (P : Ω → I → Prop) :
    expect p (fun ω => ((S.filter (P ω)).card : ℝ)) =
      ∑ i ∈ S, eventProbability p {ω | P ω i} := by
  have he : (fun ω => ((S.filter (P ω)).card : ℝ)) =
      (fun ω => ∑ i ∈ S, if ω ∈ {ω | P ω i} then (1 : ℝ) else 0) := by
    funext ω
    rw [Finset.sum_boole]
    congr 1
  rw [he, expect_finset_sum]
  apply Finset.sum_congr rfl
  intro i _
  exact expect_indicator p {ω | P ω i}

lemma exists_support_lt_of_expect_lt (p : PMF Ω) (F : Ω → ℝ) (c : ℝ)
    (h : expect p F < c) : ∃ ω ∈ p.support, F ω < c := by
  by_contra hn
  have hall : ∀ ω ∈ p.support, c ≤ F ω := by
    intro ω hω
    exact le_of_not_gt (fun hlt => hn ⟨ω,hω,hlt⟩)
  have hsum : expect p (fun _ => c) ≤ expect p F := by
    apply Finset.sum_le_sum
    intro ω _
    by_cases hω : p ω = 0
    · simp [realMass,hω]
    · exact mul_le_mul_of_nonneg_left (hall ω ((p.mem_support_iff ω).mpr hω)) (realMass_nonneg _ _)
  rw [expect_const] at hsum
  exact (not_le_of_gt h) hsum

end
end HadwigerConstant.Probability
