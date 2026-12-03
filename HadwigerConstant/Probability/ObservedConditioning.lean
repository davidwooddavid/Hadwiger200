import HadwigerConstant.Probability.ProductSplit
import HadwigerConstant.Probability.FiniteFilter

/-!
# Conditional law given one surviving copy

This is the exact positive-probability conditioning used in paper
`sg:concentration`. Start with all original independent copy samples and all
independent allocation seeds. Observe the specified surviving set and retain
the entire other-copy sample vector and all seeds. Conditioning the original
experiment on that surviving-set value gives the original independent law of
all remaining samples and seeds, with the specified set fixed. The conditional
expectation identity is proved for every function of these variables.
-/

namespace HadwigerConstant.Probability

open scoped Classical

noncomputable section

universe u v w z

variable {ι : Type v} [Fintype ι] [DecidableEq ι]
  {α : Type u} {β : Type w} {γ : Type z} [Fintype α] [Fintype β] [Fintype γ]

/-- Every positive-probability surviving-set value gives an actual supported
conditioning event in paper `sg:concentration`. -/
theorem observedCoordinateWithExtra_event_nonempty (p : ι → PMF α) (r : PMF γ)
    (i : ι) (f : α → β) (b : β) (hb : (p i).map f b ≠ 0) :
    ∃ a ∈ {a : β × (({j : ι // j ≠ i} → α) × γ) | a.1 = b},
      a ∈ ((pairPMF (productPMF p) r).map (observeCoordinateWithExtra i f)).support := by
  rw [pairPMF_observeCoordinateWithExtra]
  exact pairPMF_fst_event_nonempty _ _ b hb

/-- The original experiment conditioned on its specified surviving set,
exactly as in paper `sg:concentration`. -/
def conditionOriginalObservedWithExtra (p : ι → PMF α) (r : PMF γ)
    (i : ι) (f : α → β) (b : β) (hb : (p i).map f b ≠ 0) : PMF ((ι → α) × γ) :=
  (pairPMF (productPMF p) r).filter
    ((observeCoordinateWithExtra i f) ⁻¹' {a | a.1 = b})
    (supported_preimage_of_observed_event _ _ _
      (observedCoordinateWithExtra_event_nonempty p r i f b hb))

/-- Conditioning the original experiment and retaining all relevant variables
gives the exact independent-pair conditional law in paper `sg:concentration`. -/
theorem conditionOriginalObservedWithExtra_map (p : ι → PMF α) (r : PMF γ)
    (i : ι) (f : α → β) (b : β) (hb : (p i).map f b ≠ 0) :
    (conditionOriginalObservedWithExtra p r i f b hb).map (observeCoordinateWithExtra i f) =
      conditionPairFirst ((p i).map f)
        (pairPMF (productPMF (fun j : {j : ι // j ≠ i} => p j.val)) r) b hb := by
  rw [conditionOriginalObservedWithExtra,
    filter_map _ _ _ _ (observedCoordinateWithExtra_event_nonempty p r i f b hb)]
  simp only [pairPMF_observeCoordinateWithExtra, conditionPairFirst]

/-- All remaining original samples and all seeds retain their full independent
law after the conditioning in paper `sg:concentration`. -/
theorem conditionOriginalObservedWithExtra_joint_law (p : ι → PMF α) (r : PMF γ)
    (i : ι) (f : α → β) (b : β) (hb : (p i).map f b ≠ 0) :
    (conditionOriginalObservedWithExtra p r i f b hb).map (observeCoordinateWithExtra i f) =
      (pairPMF (productPMF (fun j : {j : ι // j ≠ i} => p j.val)) r).map (fun a => (b, a)) := by
  rw [conditionOriginalObservedWithExtra_map, conditionPairFirst_eq_map]

/-- The exact centre `E[Z_i | W_i=b]` in paper `sg:concentration`, computed
under the original positive-probability conditional experiment. -/
theorem expect_conditionOriginalObservedWithExtra (p : ι → PMF α) (r : PMF γ)
    (i : ι) (f : α → β) (b : β) (hb : (p i).map f b ≠ 0)
    (F : β × (({j : ι // j ≠ i} → α) × γ) → ℝ) :
    expect (conditionOriginalObservedWithExtra p r i f b hb)
      (fun a => F (observeCoordinateWithExtra i f a)) =
      expect (pairPMF (productPMF (fun j : {j : ι // j ≠ i} => p j.val)) r)
        (fun a => F (b, a)) := by
  rw [← expect_map, conditionOriginalObservedWithExtra_map]
  exact expect_conditionPairFirst _ _ b hb F

end

end HadwigerConstant.Probability
