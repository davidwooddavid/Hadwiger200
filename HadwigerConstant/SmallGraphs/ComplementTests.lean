import HadwigerConstant.SmallGraphs.ComplementConcentration
import HadwigerConstant.Arithmetic.SmallGraphComplementTests
import HadwigerConstant.Probability.FiniteSuccess

/-! # Simultaneous actual neighbour and matching-end bounds -/

namespace HadwigerConstant.SmallGraphs
open Graph Probability Arithmetic.SmallGraphConcentration Arithmetic.SmallGraphStageParameters
open Arithmetic.SmallGraphLocalRates Arithmetic.SmallGraphPrivateRates
open scoped Classical
noncomputable section
universe u v w
variable {V : Type u} [Fintype V] [DecidableEq V]

/-- All specified neighbour sets and all specified matching-end sets obey
the required complement inequalities simultaneously in the native copy law.
The graph-theoretic cut-test construction is separate from this probability
statement, which applies to every fixed family with the exact size bounds. -/
theorem complement_tests_success_actual_stage (G : SimpleGraph V) (p : PMF (Finset V))
    {t n : ℝ} (ht : 0 < t) (hu : 740 ≤ Real.log t) (hn1 : 1 ≤ n)
    (hn : n ≤ t ^ (6 / 5 : ℝ)) (j : ℕ)
    (hr : t / (10000 * Real.log t) ≤ stageR j t)
    (hp : ∀ I ∈ p.support, I.card ≤ stageSigma j t n)
    (E : Fin (stageN j t) → Finset V)
    (hmarginal : ∀ x, (p.toOuterMeasure {I | x ∈ I}).toReal =
      1 / ((1 + 1 / (1000000 : ℝ)) * stageR j t))
    (hcover : ∀ x, (stageN j t : ℝ) / 1000000 ≤ eligibleCount E x)
    {I : Type v} [Fintype I] {J : Type w} [Fintype J]
    (Gamma : I → Finset V) (hGamma : ∀ i, (Gamma i).card = stageK j t)
    (Ends : J → Finset V) (hEnds : ∀ i, ((Ends i).card : ℝ) ≤ 2 * (stageK j t : ℝ) / 3) :
    1 - 2 * ((Fintype.card I : ℝ) + Fintype.card J) * Real.exp (-t ^ (1 / 3 : ℝ)) ≤
      ((productPMF (fun _ : Fin (stageQ j) => survivingCopyLaw p E)).toOuterMeasure
        {W | (∀ i, ((Gamma i ∩ Finset.univ.biUnion W).card : ℝ) <
            (1 - stageEta j) * stageK j t) ∧
          ∀ i, ((Ends i ∩ Finset.univ.biUnion W).card : ℝ) < (stageK j t : ℝ) / 10}).toReal := by
  let P := productPMF (fun _ : Fin (stageQ j) => survivingCopyLaw p E)
  let Good : Sum I J → (Fin (stageQ j) → Finset V) → Prop := fun s W =>
    match s with
    | .inl i => ((Gamma i ∩ Finset.univ.biUnion W).card : ℝ) < (1 - stageEta j) * stageK j t
    | .inr i => ((Ends i ∩ Finset.univ.biUnion W).card : ℝ) < (stageK j t : ℝ) / 10
  have hEach : ∀ s, (P.toOuterMeasure {W | ¬ Good s W}).toReal ≤
      2 * Real.exp (-t ^ (1 / 3 : ℝ)) := by
    intro s
    cases s with
    | inl i =>
      have hgap : ((Gamma i).card : ℝ) * (1 - stageEta j - deviation) +
          deviation * stageR j t ≤ (1 - stageEta j) * stageK j t := by
        rw [hGamma i]
        exact neighbour_test_gap ht j
      have hh := union_threshold_failure G p ht hu hn1 hn j hr hp E hmarginal hcover
        (Gamma i) ((1 - stageEta j) * stageK j t) hgap
      convert hh using 1; congr!
      exact not_lt
    | inr i =>
      have hgap := matching_test_gap ht j (Nat.cast_nonneg (Ends i).card) (hEnds i)
      have hh := union_threshold_failure G p ht hu hn1 hn j hr hp E hmarginal hcover
        (Ends i) ((stageK j t : ℝ) / 10) hgap
      convert hh using 1; congr!
      exact not_lt
  have hh := finite_simultaneous_success P Good (2 * Real.exp (-t ^ (1 / 3 : ℝ))) hEach
  have hset : {W | ∀ s, Good s W} =
      {W | (∀ i, ((Gamma i ∩ Finset.univ.biUnion W).card : ℝ) <
          (1 - stageEta j) * stageK j t) ∧
        ∀ i, ((Ends i ∩ Finset.univ.biUnion W).card : ℝ) < (stageK j t : ℝ) / 10} := by
    ext W
    simp only [Set.mem_setOf_eq, Sum.forall, Good]
  rw [hset] at hh
  convert hh using 1
  simp only [Fintype.card_sum, Nat.cast_add]
  ring

end
end HadwigerConstant.SmallGraphs
