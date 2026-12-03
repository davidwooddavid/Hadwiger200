import HadwigerConstant.SmallGraphs.NativePrivateTail

/-! # Full actual-stage conditional private fractional bound -/

namespace HadwigerConstant.SmallGraphs
open Graph Probability Arithmetic.SmallGraphConcentration Arithmetic.SmallGraphStageParameters
open Arithmetic.SmallGraphLocalRates Arithmetic.SmallGraphPrivateRates
open scoped Classical
noncomputable section
universe u
variable {V : Type u} [Fintype V] [DecidableEq V]

/-- Conditional private fractional failure, retaining the exact native
other-copy/seed law and every actual-stage hypothesis. -/
theorem private_native_fractional_failure (G : SimpleGraph V) (p : PMF (Finset V))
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
    ((nativeConditionalLaw (survivingCopyLaw p E) i).toOuterMeasure
      {a | nativePrivateFractional G H i fixed a ≤
        (stageZeta j * (stageXi j - deviation) - deviation) * stageR j t}).toReal ≤
      2 * Real.exp (-t ^ (1 / 3 : ℝ)) := by
  let b := (stageZeta j * (stageXi j - deviation) - deviation) * stageR j t
  have h := private_conditional_allocation_failure G p ht hu hn1 hn hcard j hr hp E hmarginal hcover i H fixed hfixed htypical
  have hevent := original_native_allocation_event_probability p i E fixed hfixed
    (privateCopyWeight G H fixed) {z | z ≤ b}
  change ((originalAllocationConditional p i E fixed hfixed).toOuterMeasure
    {a | originalAllocationWeight i E Finset.univ (privateCopyWeight G H fixed) a ∈ {z | z ≤ b}}).toReal ≤ _ at h
  rw [hevent] at h
  exact (native_private_failure_le_weight_failure G (survivingCopyLaw p E) H i fixed b).trans h

end
end HadwigerConstant.SmallGraphs
