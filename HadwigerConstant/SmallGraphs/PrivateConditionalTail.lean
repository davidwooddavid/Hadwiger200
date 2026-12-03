import HadwigerConstant.SmallGraphs.OriginalAllocationMean
import HadwigerConstant.SmallGraphs.PrivateWeights
import HadwigerConstant.SmallGraphs.StageSurvival
import HadwigerConstant.SmallGraphs.Concentration
import HadwigerConstant.Probability.LowerTail
import HadwigerConstant.Arithmetic.SmallGraphStagePrivateRates

/-! # The actual conditional private-allocation failure bound -/

namespace HadwigerConstant.SmallGraphs
open Graph Probability Arithmetic.SmallGraphConcentration Arithmetic.SmallGraphStageParameters
open Arithmetic.SmallGraphLocalRates Arithmetic.SmallGraphPrivateRates
open scoped BigOperators Classical
noncomputable section
universe u
variable {V : Type u} [Fintype V] [DecidableEq V]

/-- Every actual conditional expected retained weight is at least zeta
times its fixed-copy total. The exact sampling marginals and eligibility
coverage discharge every containing-probability assumption. -/
theorem original_conditional_weight_mean_lower (p : PMF (Finset V))
    {t : ℝ} (ht : 0 < t) (hu : 740 ≤ Real.log t) (j : ℕ)
    (hr : t / (10000 * Real.log t) ≤ stageR j t)
    (E : Fin (stageN j t) → Finset V)
    (hmarginal : ∀ v, (p.toOuterMeasure {I | v ∈ I}).toReal =
      1 / ((1 + 1 / (1000000 : ℝ)) * stageR j t))
    (hcover : ∀ v, (stageN j t : ℝ) / 1000000 ≤ eligibleCount E v)
    (i : Fin (stageQ j)) (fixed : Finset V) (hfixed : survivingCopyLaw p E fixed ≠ 0)
    (w : V → ℝ) (hw : ∀ v, 0 ≤ w v) :
    stageZeta j * (∑ v ∈ fixed, w v) ≤
      expect (originalAllocationConditional p i E fixed hfixed)
        (originalAllocationWeight i E Finset.univ w) := by
  rw [original_conditional_allocation_mean, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro v hv
  let pi := eventProbability (survivingCopyLaw p E) {S : Finset V | v ∈ S}
  have hpi0 : 0 < pi := eventProbability_pos_of_mem (survivingCopyLaw p E) _ fixed hfixed hv
  have hpi : pi ≤ stageSurvivalBound j t := stage_survival_bound p ht hu j hr E hmarginal hcover v
  have hret := stage_retention_bound ht j hpi0 hpi
  rw [retentionAverage_formula (stageQ j) (one_le_stageQ j) pi hpi0] at hret
  have hmul := mul_le_mul_of_nonneg_left hret.le (hw v)
  simpa only [reciprocalRetention, mul_comm] using hmul

/-- The chosen dual optimum has exactly the required total, so the
previous mean estimate applies to the manuscript's fixed-copy weights. -/
theorem original_private_weight_mean_lower (G : SimpleGraph V) (p : PMF (Finset V))
    {t : ℝ} (ht : 0 < t) (hu : 740 ≤ Real.log t) (j : ℕ)
    (hr : t / (10000 * Real.log t) ≤ stageR j t)
    (E : Fin (stageN j t) → Finset V)
    (hmarginal : ∀ v, (p.toOuterMeasure {I | v ∈ I}).toReal =
      1 / ((1 + 1 / (1000000 : ℝ)) * stageR j t))
    (hcover : ∀ v, (stageN j t : ℝ) / 1000000 ≤ eligibleCount E v)
    (i : Fin (stageQ j)) (H fixed : Finset V) (hfixed : survivingCopyLaw p E fixed ≠ 0) :
    stageZeta j * fractionalChromaticNumber (G.induce ((H ∩ fixed : Finset V) : Set V)) ≤
      expect (originalAllocationConditional p i E fixed hfixed)
        (originalAllocationWeight i E Finset.univ (privateCopyWeight G H fixed)) := by
  have h := original_conditional_weight_mean_lower p ht hu j hr E hmarginal hcover i fixed hfixed
    (privateCopyWeight G H fixed) (fun v => (privateCopyWeight_bounds G H fixed v).1)
  rw [privateCopyWeight_total] at h
  exact h

/-- Conditional on a typical positive-probability whole copy, the
actual allocation weight fails the private target with probability at
most2 exp(-t^(1/3)). The existing conditional concentration is applied
with its own actual expectation centre. -/
theorem private_conditional_allocation_failure (G : SimpleGraph V) (p : PMF (Finset V))
    {t n : ℝ} (ht : 0 < t) (hu : 740 ≤ Real.log t) (hn1 : 1 ≤ n)
    (hn : n ≤ t ^ (6 / 5 : ℝ)) (hcard : (Fintype.card V : ℝ) ≤ n) (j : ℕ)
    (hr : t / (10000 * Real.log t) ≤ stageR j t)
    (hp : ∀ I ∈ p.support, I.card ≤ stageSigma j t n)
    (E : Fin (stageN j t) → Finset V)
    (hmarginal : ∀ v, (p.toOuterMeasure {I | v ∈ I}).toReal =
      1 / ((1 + 1 / (1000000 : ℝ)) * stageR j t))
    (hcover : ∀ v, (stageN j t : ℝ) / 1000000 ≤ eligibleCount E v)
    (i : Fin (stageQ j)) (H fixed : Finset V) (hfixed : survivingCopyLaw p E fixed ≠ 0)
    (htypical : (stageXi j - deviation) * stageR j t <
      fractionalChromaticNumber (G.induce ((H ∩ fixed : Finset V) : Set V))) :
    ((originalAllocationConditional p i E fixed hfixed).toOuterMeasure
      {a | originalAllocationWeight i E Finset.univ (privateCopyWeight G H fixed) a ≤
        (stageZeta j * (stageXi j - deviation) - deviation) * stageR j t}).toReal ≤
      2 * Real.exp (-t ^ (1 / 3 : ℝ)) := by
  have hmean := original_private_weight_mean_lower G p ht hu j hr E hmarginal hcover i H fixed hfixed
  have hstrict := mul_lt_mul_of_pos_left htypical (stageZeta_pos j)
  have hMeanBound : stageZeta j * (stageXi j - deviation) * stageR j t ≤
      expect (originalAllocationConditional p i E fixed hfixed)
        (originalAllocationWeight i E Finset.univ (privateCopyWeight G H fixed)) := by
    nlinarith only [hmean, hstrict]
  have hbad := lower_tail_le_centered_tail (originalAllocationConditional p i E fixed hfixed)
    (originalAllocationWeight i E Finset.univ (privateCopyWeight G H fixed))
    (stageZeta j * (stageXi j - deviation) * stageR j t) (deviation * stageR j t) hMeanBound
  have hthreshold : (stageZeta j * (stageXi j - deviation) - deviation) * stageR j t =
      stageZeta j * (stageXi j - deviation) * stageR j t - deviation * stageR j t := by ring
  rw [hthreshold]
  exact hbad.trans (allocation_concentration p ht hu hn1 hn hcard j (stageQ j) le_rfl hr le_rfl hp i E fixed
    hfixed (privateCopyWeight G H fixed) (privateCopyWeight_bounds G H fixed))

end
end HadwigerConstant.SmallGraphs
