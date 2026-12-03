import HadwigerConstant.IntermediateDensity.PartitionParameters
import HadwigerConstant.Probability.UniformSampleMean
import HadwigerConstant.Probability.FiniteUnion
import HadwigerConstant.Probability.BernoulliObservation
import HadwigerConstant.Graph.ClosedNeighbourhood

/-!
# The actual simultaneous partition event

The two families of bad events concern vertices and distinct vertex
pairs in the same fixed-size sample. Their union bound supplies one
actual subset with both required graph properties. The separate tail
calculations remain explicit hypotheses of this assembly helper.
-/

set_option autoImplicit false
namespace HadwigerConstant.IntermediateDensity
open Graph Probability Arithmetic.IntermediateDensity
open scoped Classical
universe u
variable {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V)

theorem exists_partition_of_tail_bounds (t N : ℕ) (p : ℝ)
    (hN : N ≤ Fintype.card V)
    (hn : 27 * Real.exp 11 ≤ (Fintype.card V : ℝ))
    (hdegree : ∀ v : V,
      eventProbability (uniformSubset N hN)
        {S | v ∈ S.val ∧ ((G.neighborFinset v ∩ S.val).card : ℝ) < p * N} ≤
          Real.exp (-(1 / 50000 : ℝ) * Fintype.card V))
    (hcommon : ∀ v w : V, v ≠ w →
      eventProbability (uniformSubset N hN)
        {S | ((commonNeighbours G v w ∩ S.valᶜ).card : ℝ) ≤ 5 * t} ≤
          Real.exp (-(1 / 50000 : ℝ) * Fintype.card V)) :
    ∃ S : Finset V, S.card = N ∧
      (∀ v ∈ S, p * N ≤ ((G.neighborFinset v ∩ S).card : ℝ)) ∧
      (∀ v w : V, v ≠ w → 5 * (t : ℝ) < (commonNeighbours G v w ∩ Sᶜ).card) := by
  let P : V ⊕ (V × V) → SizedSubset V N → Prop
    | .inl v, S => v ∈ S.val → p * N ≤ ((G.neighborFinset v ∩ S.val).card : ℝ)
    | .inr (v, w), S => v ≠ w → 5 * (t : ℝ) < (commonNeighbours G v w ∩ S.valᶜ).card
  have heach (i : V ⊕ (V × V)) :
      ((uniformSubset N hN).toOuterMeasure {S | ¬ P i S}).toReal ≤
        Real.exp (-(1 / 50000 : ℝ) * Fintype.card V) := by
    cases i with
    | inl v => simpa only [P, _root_.not_imp, not_le, eventProbability] using hdegree v
    | inr x =>
      obtain ⟨v, w⟩ := x
      by_cases hvw : v = w
      · simpa [P, hvw] using (Real.exp_pos (-(1 / 50000 : ℝ) * Fintype.card V)).le
      · simpa [P, hvw, eventProbability] using hcommon v w hvw
  have hsum := Finset.sum_le_sum (s := Finset.univ) (fun i _ => heach i)
  have hbig : (1500000 : ℝ) ≤ Fintype.card V := by
    have := exp_eleven_large
    linarith
  have hcount : (Fintype.card (V ⊕ (V × V)) : ℝ) ≤ 2 * (Fintype.card V : ℝ) ^ 2 := by
    simp only [Fintype.card_sum, Fintype.card_prod, Nat.cast_add, Nat.cast_mul]
    nlinarith only [hbig]
  have htotal : (∑ i : V ⊕ (V × V),
      ((uniformSubset N hN).toOuterMeasure {S | ¬ P i S}).toReal) < 1 := by
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hsum
    have hcard := mul_le_mul_of_nonneg_right hcount
      (Real.exp_pos (-(1 / 50000 : ℝ) * Fintype.card V)).le
    exact hsum.trans hcard |>.trans_lt (partition_union_bound _ hn)
  obtain ⟨S, _hSupport, hS⟩ := exists_support_forall_of_sum_failure_lt_one (uniformSubset N hN) P htotal
  exact ⟨S.val, S.property, fun v hv => hS (.inl v) hv, fun v w hvw => hS (.inr (v, w)) hvw⟩

end HadwigerConstant.IntermediateDensity
