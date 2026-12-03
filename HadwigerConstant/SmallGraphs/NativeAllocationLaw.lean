import HadwigerConstant.SmallGraphs.OriginalAllocationMean

/-! # Exact scalar law under native whole-copy conditioning -/

namespace HadwigerConstant.SmallGraphs
open Graph Probability
open scoped Classical
noncomputable section
universe u
variable {V : Type u} [Fintype V] [DecidableEq V]

def nativeConditionalLaw (p : PMF (Finset V)) {q : ℕ} (i : Fin q) :
    PMF (({j : Fin q // j ≠ i} → Finset V) × Seeds V q) :=
  pairPMF (productPMF (fun _ : {j : Fin q // j ≠ i} => p)) (seedLaw V q)

def nativeAllocationWeight {q : ℕ} (i : Fin q) (fixed : Finset V) (w : V → ℝ)
    (a : ({j : Fin q // j ≠ i} → Finset V) × Seeds V q) : ℝ :=
  allocationWeight Finset.univ (reconstructedCopies i fixed a.1) i w a.2

/-- The original conditioned sample law and the native whole-copy law
give exactly the same allocation-weight distribution, for every fixed
weighting. This transports event probabilities as well as expectations. -/
theorem original_native_allocation_scalar_law (p : PMF (Finset V)) {q N : ℕ}
    (i : Fin q) (E : Fin N → Finset V) (fixed : Finset V)
    (hfixed : survivingCopyLaw p E fixed ≠ 0) (w : V → ℝ) :
    (originalAllocationConditional p i E fixed hfixed).map (originalAllocationWeight i E Finset.univ w) =
      (nativeConditionalLaw (survivingCopyLaw p E) i).map (nativeAllocationWeight i fixed w) := by
  let otherLaw := productPMF (fun _ : {j : Fin q // j ≠ i} => copyLaw p N)
  let observe : ({j : Fin q // j ≠ i} → CopySamples p N) × Seeds V q →
      ({j : Fin q // j ≠ i} → Finset V) × Seeds V q :=
    fun a => (fun j => copySurviving E (a.1 j), a.2)
  have hlaw : (pairPMF otherLaw (seedLaw V q)).map observe = nativeConditionalLaw (survivingCopyLaw p E) i := by
    change (pairPMF otherLaw (seedLaw V q)).map
      (fun a => ((fun other j => copySurviving E (other j)) a.1, a.2)) = _
    rw [pairPMF_map_first otherLaw (seedLaw V q) (fun other j => copySurviving E (other j))]
    change pairPMF ((productPMF (fun _ : {j : Fin q // j ≠ i} => copyLaw p N)).map
      (fun other j => copySurviving E (other j))) (seedLaw V q) = _
    rw [productPMF_map_coordinates]
    rfl
  have hraw : originalAllocationWeight (p := p) i E Finset.univ w =
      observedAllocationWeight i E Finset.univ w ∘ observeCoordinateWithExtra i (copySurviving E) := by
    funext a
    exact originalAllocationWeight_factors i E Finset.univ w a
  rw [originalAllocationConditional, hraw, ← PMF.map_comp,
    conditionOriginalObservedWithExtra_joint_law, PMF.map_comp]
  rw [← hlaw, PMF.map_comp]
  rfl

/-- Every scalar event has exactly the same probability under the two
full experiments. No unsupported conditional outcome is selected. -/
theorem original_native_allocation_event_probability (p : PMF (Finset V)) {q N : ℕ}
    (i : Fin q) (E : Fin N → Finset V) (fixed : Finset V)
    (hfixed : survivingCopyLaw p E fixed ≠ 0) (w : V → ℝ) (S : Set ℝ) :
    ((originalAllocationConditional p i E fixed hfixed).toOuterMeasure
      {a | originalAllocationWeight i E Finset.univ w a ∈ S}).toReal =
    ((nativeConditionalLaw (survivingCopyLaw p E) i).toOuterMeasure
      {a | nativeAllocationWeight i fixed w a ∈ S}).toReal := by
  have h := congrArg (fun P : PMF ℝ => (P.toOuterMeasure S).toReal)
    (original_native_allocation_scalar_law p i E fixed hfixed w)
  simp only [PMF.toOuterMeasure_map_apply] at h
  exact h

end
end HadwigerConstant.SmallGraphs
