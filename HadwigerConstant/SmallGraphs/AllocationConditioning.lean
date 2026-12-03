import HadwigerConstant.SmallGraphs.ConditionalAllocation
import HadwigerConstant.Probability.ObservedConditioning

/-!
# Transporting allocation concentration to the original conditional experiment

Paper `sg:concentration` conditions the original samples on one positive-mass
surviving-set value. Grouping the other original samples by copy and flattening
them back to individual independent coordinates preserve their full joint law.
This file identifies the original conditional allocation distribution and its
actual conditional expectation with the product experiment already checked.
-/

namespace HadwigerConstant.SmallGraphs

open Graph Probability
open scoped Classical

noncomputable section

universe u

variable {V : Type u} [Fintype V] [DecidableEq V]

/-- One copy's original sample vector in paper `sg:concentration`. -/
abbrev CopySamples (p : PMF (Finset V)) (N : ℕ) := Fin N → p.support

/-- One copy's actual independent sample law in paper `sg:concentration`. -/
def copyLaw (p : PMF (Finset V)) (N : ℕ) : PMF (CopySamples p N) :=
  productPMF (fun _ => onSupport p)

/-- The surviving set observed from one original copy in `sg:concentration`. -/
def copySurviving {p : PMF (Finset V)} {N : ℕ} (E : Fin N → Finset V)
    (a : CopySamples p N) : Finset V := survivingSet E (fun k => (a k).val)

omit [DecidableEq V] in
/-- Grouping the actual independent samples by copies preserves the whole
sampling law in paper `sg:concentration`. -/
theorem sampleLaw_grouped (p : PMF (Finset V)) (q N : ℕ) :
    (sampleLaw p q N).map (Equiv.curry (Fin q) (Fin N) p.support) =
      productPMF (fun _ : Fin q => copyLaw p N) :=
  productPMF_curry (fun (_ : Fin q) (_ : Fin N) => onSupport p)

/-- The original sample/seed experiment conditioned on the specified surviving
copy, as required by paper `sg:concentration`. -/
def originalAllocationConditional (p : PMF (Finset V)) {q N : ℕ} (i : Fin q)
    (E : Fin N → Finset V) (fixed : Finset V)
    (hfixed : (copyLaw p N).map (copySurviving E) fixed ≠ 0) :
    PMF ((Fin q → CopySamples p N) × Seeds V q) :=
  conditionOriginalObservedWithExtra (fun _ : Fin q => copyLaw p N) (seedLaw V q)
    i (copySurviving E) fixed hfixed

/-- The allocation total in the original experiment of paper `sg:concentration`,
with the weighting chosen after the specified set has been fixed. -/
def originalAllocationWeight {p : PMF (Finset V)} {q N : ℕ} (i : Fin q)
    (E : Fin N → Finset V) (C : Finset (Fin q)) (w : V → ℝ)
    (a : (Fin q → CopySamples p N) × Seeds V q) : ℝ :=
  allocationWeight C (fun j => copySurviving E (a.1 j)) i w a.2

/-- Reconstruct the copies from the observed fixed set and all other original
copy vectors in paper `sg:concentration`. -/
def fixedCopiesGrouped {p : PMF (Finset V)} {q N : ℕ} (i : Fin q) (E : Fin N → Finset V)
    (fixed : Finset V) (a : {j : Fin q // j ≠ i} → CopySamples p N) (j : Fin q) : Finset V :=
  if h : j = i then fixed else copySurviving E (a ⟨j, h⟩)

/-- Allocation is a function of the exact sufficient observation retained
when conditioning in paper `sg:concentration`. -/
def observedAllocationWeight {p : PMF (Finset V)} {q N : ℕ} (i : Fin q)
    (E : Fin N → Finset V) (C : Finset (Fin q)) (w : V → ℝ)
    (a : Finset V × (({j : Fin q // j ≠ i} → CopySamples p N) × Seeds V q)) : ℝ :=
  allocationWeight C (fixedCopiesGrouped i E a.1 a.2.1) i w a.2.2

/-- The original allocation uses its own original sample vector only through
the specified surviving set, exactly as in paper `sg:concentration`. -/
theorem originalAllocationWeight_factors {p : PMF (Finset V)} {q N : ℕ} (i : Fin q)
    (E : Fin N → Finset V) (C : Finset (Fin q)) (w : V → ℝ)
    (a : (Fin q → CopySamples p N) × Seeds V q) :
    originalAllocationWeight i E C w a = observedAllocationWeight i E C w
      (observeCoordinateWithExtra i (copySurviving E) a) := by
  have hcopies : fixedCopiesGrouped i E (copySurviving E (a.1 i)) (fun j => a.1 j.val) =
      fun j => copySurviving E (a.1 j) := by
    funext j
    by_cases h : j = i
    · subst j
      simp [fixedCopiesGrouped]
    · simp only [fixedCopiesGrouped, dif_neg h]
  change allocationWeight C (fun j => copySurviving E (a.1 j)) i w a.2 =
    allocationWeight C (fixedCopiesGrouped i E (copySurviving E (a.1 i)) (fun j => a.1 j.val)) i w a.2
  rw [hcopies]

/-- Flattened remaining samples grouped back into their original copies in
paper `sg:concentration`, retaining every seed unchanged. -/
def groupOtherSamples {p : PMF (Finset V)} {q N : ℕ} (i : Fin q)
    (a : OtherSamples p i N × Seeds V q) :
    ({j : Fin q // j ≠ i} → CopySamples p N) × Seeds V q :=
  (Equiv.curry {j : Fin q // j ≠ i} (Fin N) p.support a.1, a.2)

/-- Grouping the remaining individual samples preserves their entire joint
law with the allocation seeds in paper `sg:concentration`. -/
theorem otherSampleLaw_grouped (p : PMF (Finset V)) {q : ℕ} (i : Fin q) (N : ℕ) :
    (pairPMF (otherSampleLaw p i N) (seedLaw V q)).map (groupOtherSamples i) =
      pairPMF (productPMF (fun _ : {j : Fin q // j ≠ i} => copyLaw p N)) (seedLaw V q) := by
  change (pairPMF (otherSampleLaw p i N) (seedLaw V q)).map
    (fun a => (Equiv.curry {j : Fin q // j ≠ i} (Fin N) p.support a.1, a.2)) = _
  rw [pairPMF_map_first]
  exact congrArg (fun Q => pairPMF Q (seedLaw V q))
    (productPMF_curry (fun (_ : {j : Fin q // j ≠ i}) (_ : Fin N) => onSupport p))

/-- Grouping is only a change of representation of the fixed-copy allocation
functional in paper `sg:concentration`. -/
theorem observedAllocationWeight_grouped {p : PMF (Finset V)} {q N : ℕ} (i : Fin q)
    (E : Fin N → Finset V) (fixed : Finset V) (C : Finset (Fin q)) (w : V → ℝ)
    (a : OtherSamples p i N × Seeds V q) :
    observedAllocationWeight i E C w (fixed, groupOtherSamples i a) =
      conditionalAllocationWeight i E fixed C w a := by
  rfl

/-- The original conditional allocation has exactly the checked remaining-
sample/seed product distribution in paper `sg:concentration`. -/
theorem originalAllocationConditional_scalar_law (p : PMF (Finset V)) {q N : ℕ} (i : Fin q)
    (E : Fin N → Finset V) (fixed : Finset V)
    (hfixed : (copyLaw p N).map (copySurviving E) fixed ≠ 0)
    (C : Finset (Fin q)) (w : V → ℝ) :
    (originalAllocationConditional p i E fixed hfixed).map (originalAllocationWeight i E C w) =
      (pairPMF (otherSampleLaw p i N) (seedLaw V q)).map (conditionalAllocationWeight i E fixed C w) := by
  have hraw : originalAllocationWeight (p := p) i E C w =
      observedAllocationWeight i E C w ∘ observeCoordinateWithExtra i (copySurviving E) := by
    funext a
    exact originalAllocationWeight_factors i E C w a
  have hflat : conditionalAllocationWeight (p := p) i E fixed C w =
      (fun a => observedAllocationWeight i E C w (fixed, a)) ∘ groupOtherSamples i := by
    funext a
    exact (observedAllocationWeight_grouped i E fixed C w a).symm
  rw [originalAllocationConditional, hraw, ← PMF.map_comp,
    conditionOriginalObservedWithExtra_joint_law, PMF.map_comp]
  calc
    _ = (pairPMF (productPMF (fun _ : {j : Fin q // j ≠ i} => copyLaw p N))
        (seedLaw V q)).map (fun a => observedAllocationWeight i E C w (fixed, a)) := by
      rfl
    _ = ((pairPMF (otherSampleLaw p i N) (seedLaw V q)).map (groupOtherSamples i)).map
        (fun a => observedAllocationWeight i E C w (fixed, a)) := by
      rw [otherSampleLaw_grouped]
    _ = _ := by
      rw [PMF.map_comp, ← hflat]

/-- The actual original conditional expectation centre equals the remaining-
product expectation used in the allocation proof of paper `sg:concentration`. -/
theorem expect_originalAllocationConditional (p : PMF (Finset V)) {q N : ℕ} (i : Fin q)
    (E : Fin N → Finset V) (fixed : Finset V)
    (hfixed : (copyLaw p N).map (copySurviving E) fixed ≠ 0)
    (C : Finset (Fin q)) (w : V → ℝ) :
    expect (originalAllocationConditional p i E fixed hfixed) (originalAllocationWeight i E C w) =
      expect (pairPMF (otherSampleLaw p i N) (seedLaw V q)) (conditionalAllocationWeight i E fixed C w) := by
  have hraw : originalAllocationWeight (p := p) i E C w =
      observedAllocationWeight i E C w ∘ observeCoordinateWithExtra i (copySurviving E) := by
    funext a
    exact originalAllocationWeight_factors i E C w a
  calc
    _ = expect (pairPMF (productPMF (fun _ : {j : Fin q // j ≠ i} => copyLaw p N)) (seedLaw V q))
        (fun a => observedAllocationWeight i E C w (fixed, a)) := by
      rw [originalAllocationConditional, hraw]
      exact expect_conditionOriginalObservedWithExtra
        (fun _ : Fin q => copyLaw p N) (seedLaw V q) i (copySurviving E) fixed hfixed
        (observedAllocationWeight i E C w)
    _ = _ := by
      rw [← otherSampleLaw_grouped p i N, expect_map]
      rfl

/-- Paper `sg:concentration`: the allocation tail under the original positive-
probability conditional experiment, with its actual conditional expectation.
Only the final numerical comparison with `t^(1/3)` remains to be applied. -/
theorem original_conditional_allocation_concentration (p : PMF (Finset V)) {q N : ℕ} (i : Fin q)
    (E : Fin N → Finset V) (fixed : Finset V)
    (hfixed : (copyLaw p N).map (copySurviving E) fixed ≠ 0)
    (C : Finset (Fin q)) (w : V → ℝ) (hw : ∀ v, w v ∈ Set.Icc 0 1) (σ : ℕ)
    (hp : ∀ I ∈ p.support, I.card ≤ σ)
    (horder : (Fintype.card V : ℝ) ≤ (q : ℝ) * (N : ℝ) * (σ : ℝ) ^ 2)
    (s : ℝ) (hs : 0 ≤ s) :
    ((originalAllocationConditional p i E fixed hfixed).toOuterMeasure
      {a | s ≤ |originalAllocationWeight i E C w a -
        expect (originalAllocationConditional p i E fixed hfixed) (originalAllocationWeight i E C w)|}).toReal ≤
      2 * Real.exp (-s ^ 2 / (10 * (q : ℝ) * (N : ℝ) * (σ : ℝ) ^ 2)) := by
  have hscalar := originalAllocationConditional_scalar_law p i E fixed hfixed C w
  have hevent := congrArg (fun Q : PMF ℝ => Q.toOuterMeasure
    {z | s ≤ |z - expect (pairPMF (otherSampleLaw p i N) (seedLaw V q))
      (conditionalAllocationWeight i E fixed C w)|}) hscalar
  rw [PMF.toOuterMeasure_map_apply, PMF.toOuterMeasure_map_apply] at hevent
  have hevent' := congrArg ENNReal.toReal hevent
  simp only [Set.preimage_setOf_eq] at hevent'
  rw [expect_originalAllocationConditional, hevent']
  exact conditional_allocation_product_concentration_common i E fixed C w hw σ hp horder s hs

end

end HadwigerConstant.SmallGraphs
