import HadwigerConstant.SmallGraphs.ConditionalAllocationMean
import HadwigerConstant.SmallGraphs.SurvivingCopyLaw

/-! # The exact mean under the paper's original conditional experiment -/

namespace HadwigerConstant.SmallGraphs
open Graph Probability
open scoped BigOperators Classical
noncomputable section
universe u
variable {V : Type u} [Fintype V] [DecidableEq V]

/-- The original sample/seed experiment, conditioned on one whole
surviving copy, has exactly the binomial retention mean used in the
private-set proof. The weighting remains fixed throughout conditioning. -/
theorem original_conditional_allocation_mean (p : PMF (Finset V)) {q N : ℕ}
    (i : Fin q) (E : Fin N → Finset V) (fixed : Finset V)
    (hfixed : survivingCopyLaw p E fixed ≠ 0) (w : V → ℝ) :
    expect (originalAllocationConditional p i E fixed hfixed)
      (originalAllocationWeight i E Finset.univ w) =
      ∑ v ∈ fixed, w v * reciprocalRetention q
        (eventProbability (survivingCopyLaw p E) {S | v ∈ S}) := by
  let otherLaw := productPMF (fun _ : {j : Fin q // j ≠ i} => copyLaw p N)
  let nativeLaw := productPMF (fun _ : {j : Fin q // j ≠ i} => survivingCopyLaw p E)
  let observe : ({j : Fin q // j ≠ i} → CopySamples p N) × Seeds V q →
      ({j : Fin q // j ≠ i} → Finset V) × Seeds V q :=
    fun a => (fun j => copySurviving E (a.1 j), a.2)
  let F : (({j : Fin q // j ≠ i} → Finset V) × Seeds V q) → ℝ :=
    fun a => allocationWeight Finset.univ (reconstructedCopies i fixed a.1) i w a.2
  have hlaw : (pairPMF otherLaw (seedLaw V q)).map observe = pairPMF nativeLaw (seedLaw V q) := by
    change (pairPMF otherLaw (seedLaw V q)).map
      (fun a => ((fun other j => copySurviving E (other j)) a.1, a.2)) = _
    rw [pairPMF_map_first otherLaw (seedLaw V q) (fun other j => copySurviving E (other j))]
    change pairPMF ((productPMF (fun _ : {j : Fin q // j ≠ i} => copyLaw p N)).map
      (fun other j => copySurviving E (other j))) (seedLaw V q) = _
    rw [productPMF_map_coordinates]
    rfl
  have hfunctional : (fun a : ({j : Fin q // j ≠ i} → CopySamples p N) × Seeds V q =>
      observedAllocationWeight i E Finset.univ w (fixed, a)) = F ∘ observe := by
    funext a
    rfl
  have hraw : originalAllocationWeight (p := p) i E Finset.univ w =
      observedAllocationWeight i E Finset.univ w ∘ observeCoordinateWithExtra i (copySurviving E) := by
    funext a
    exact originalAllocationWeight_factors i E Finset.univ w a
  calc
    _ = expect (pairPMF otherLaw (seedLaw V q))
        (fun a => observedAllocationWeight i E Finset.univ w (fixed, a)) := by
      rw [originalAllocationConditional, hraw]
      exact expect_conditionOriginalObservedWithExtra
        (fun _ : Fin q => copyLaw p N) (seedLaw V q) i (copySurviving E) fixed hfixed
        (observedAllocationWeight i E Finset.univ w)
    _ = expect (pairPMF nativeLaw (seedLaw V q)) F := by
      rw [← hlaw, expect_map, hfunctional]
      rfl
    _ = _ := conditional_allocation_mean (survivingCopyLaw p E) i fixed hfixed w

end
end HadwigerConstant.SmallGraphs
