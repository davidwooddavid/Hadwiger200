import HadwigerConstant.Probability.FiniteMapExpectations

/-!
# Conditioning commutes with observing a finite experiment

In paper `sg:concentration`, conditioning on one surviving set can be performed
after observing that set and all remaining samples and seeds. This file proves
the exact PMF-filter identity, rather than assuming a conditional law from
unconditional marginal statements.
-/

namespace HadwigerConstant.Probability

open scoped BigOperators Classical

noncomputable section

universe u v

variable {α : Type u} {β : Type v} [Fintype α] [Fintype β]

omit [Fintype α] [Fintype β] in
/-- A positive observed conditioning event has an actual supported preimage
in the original experiment of paper `sg:concentration`. -/
theorem supported_preimage_of_observed_event (p : PMF α) (f : α → β) (S : Set β)
    (h : ∃ b ∈ S, b ∈ (p.map f).support) :
    ∃ a ∈ f ⁻¹' S, a ∈ p.support := by
  obtain ⟨b, hb, hsupport⟩ := h
  obtain ⟨a, ha, rfl⟩ := (p.mem_support_map_iff f b).mp hsupport
  exact ⟨a, hb, ha⟩

/-- The exact conditional pushforward law needed by paper `sg:concentration`. -/
theorem filter_map (p : PMF α) (f : α → β) (S : Set β)
    (hsource : ∃ a ∈ f ⁻¹' S, a ∈ p.support)
    (htarget : ∃ b ∈ S, b ∈ (p.map f).support) :
    (p.filter (f ⁻¹' S) hsource).map f = (p.map f).filter S htarget := by
  have hden : (∑' a : α, (f ⁻¹' S).indicator p a) =
      ∑' b : β, S.indicator (p.map f) b := by
    rw [← PMF.toOuterMeasure_apply, ← PMF.toOuterMeasure_apply, PMF.toOuterMeasure_map_apply]
  apply PMF.ext
  intro b
  rw [PMF.map_apply, PMF.filter_apply]
  simp_rw [PMF.filter_apply, hden]
  by_cases hb : b ∈ S
  · rw [Set.indicator_of_mem hb, PMF.map_apply]
    simp only [tsum_fintype]
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro a _
    by_cases hab : b = f a
    · have ha : a ∈ f ⁻¹' S := by simpa only [Set.mem_preimage, ← hab] using hb
      simp [hab, ha]
    · simp [hab]
  · rw [Set.indicator_of_notMem hb, zero_mul, tsum_fintype]
    apply Finset.sum_eq_zero
    intro a _
    by_cases hab : b = f a
    · have ha : a ∉ f ⁻¹' S := by simpa only [Set.mem_preimage, ← hab] using hb
      simp [hab, ha]
    · simp [hab]

end

end HadwigerConstant.Probability
