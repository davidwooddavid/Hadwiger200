import HadwigerConstant.Probability.BernoulliChernoff

/-!
# Simultaneous list bounds in one actual colour reservation

Paper7.4 applies a union bound to retained prefix lists and the lists of
vertices with many prefix neighbours. All lists use the same colour
coordinates. This file extracts one actual reservation from the exact
Chernoff probabilities and a finite total-failure budget below one.
-/

set_option autoImplicit false

namespace HadwigerConstant.Probability

open MeasureTheory
open scoped BigOperators Classical

universe u v w

/-- The finite union bound supplies an actual outcome outside every
bad event when their proved total probability bound is below one. -/
theorem exists_avoiding_finite_events {Ω : Type u} [Fintype Ω]
    [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
    {I : Type v} [Fintype I] (P : PMF Ω) (Bad : I → Set Ω) (δ : ℝ)
    (hprob : ∀ i, P.toMeasure.real (Bad i) ≤ δ)
    (hbudget : (Fintype.card I : ℝ) * δ < 1) : ∃ ω, ∀ i, ω ∉ Bad i := by
  by_contra hn
  push Not at hn
  have hcover : (⋃ i, Bad i) = Set.univ := by
    ext ω
    simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    exact hn ω
  have hu := measureReal_iUnion_fintype_le (μ := P.toMeasure) Bad
  have hs : (∑ i, P.toMeasure.real (Bad i)) ≤ (Fintype.card I : ℝ) * δ := by
    simpa using Finset.sum_le_sum (s := Finset.univ) (fun i _ => hprob i)
  rw [hcover, probReal_univ] at hu
  linarith

/-- Simultaneous lower and upper list counts in the shared-colour
reservation experiment of7.4. Every probability bound comes from the
proved exact binomial Chernoff inequalities. -/
theorem exists_reservation_thresholds {Color : Type u} [Fintype Color] [DecidableEq Color]
    [MeasurableSpace (Color → Bool)] [MeasurableSingletonClass (Color → Bool)]
    {I : Type v} [Fintype I] {J : Type w} [Fintype J]
    (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (lower : I → Finset Color) (upper : J → Finset Color)
    (hμlower : ∀ i, 0 < p * (lower i).card) (hμupper : ∀ j, 0 < p * (upper j).card)
    (a : ℝ) (ha : 0 < a) (δ : ℝ)
    (hlower : ∀ i, Real.exp (-a ^ 2 / (2 * (p * (lower i).card))) ≤ δ)
    (hupper : ∀ j, Real.exp (-a ^ 2 / (2 * (p * (upper j).card + a / 3))) ≤ δ)
    (hbudget : ((Fintype.card I + Fintype.card J : ℕ) : ℝ) * δ < 1) :
    ∃ ω : Color → Bool,
      (∀ i, p * (lower i).card - a ≤ selectionCount (lower i) ω) ∧
      ∀ j, selectionCount (upper j) ω ≤ p * (upper j).card + a := by
  let P := reservationPMF (ι := Color) p hp0 hp1
  let Bad : I ⊕ J → Set (Color → Bool) := Sum.elim
    (fun i => {ω | selectionCount (lower i) ω < p * (lower i).card - a})
    (fun j => {ω | p * (upper j).card + a < selectionCount (upper j) ω})
  have hprob : ∀ i, P.toMeasure.real (Bad i) ≤ δ := by
    intro i
    cases i with
    | inl i =>
        apply (measureReal_mono (μ := P.toMeasure) (show Bad (.inl i) ⊆
          {ω | selectionCount (lower i) ω ≤ p * (lower i).card - a} from
            by
              intro ω h
              change selectionCount (lower i) ω ≤ p * (lower i).card - a
              exact (show selectionCount (lower i) ω < p * (lower i).card - a from h).le)).trans
        exact (reservation_lower_tail p hp0 hp1 (lower i) (hμlower i) a ha).trans (hlower i)
    | inr j =>
        apply (measureReal_mono (μ := P.toMeasure) (show Bad (.inr j) ⊆
          {ω | p * (upper j).card + a ≤ selectionCount (upper j) ω} from
            by
              intro ω h
              change p * (upper j).card + a ≤ selectionCount (upper j) ω
              exact (show p * (upper j).card + a < selectionCount (upper j) ω from h).le)).trans
        exact (reservation_upper_tail p hp0 hp1 (upper j) (hμupper j) a ha).trans (hupper j)
  obtain ⟨ω, hω⟩ := exists_avoiding_finite_events P Bad δ hprob
    (by simpa only [Fintype.card_sum] using hbudget)
  refine ⟨ω, ?_, ?_⟩
  · intro i
    exact le_of_not_gt (hω (.inl i))
  · intro j
    exact le_of_not_gt (hω (.inr j))

end HadwigerConstant.Probability
