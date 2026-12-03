import HadwigerConstant.SmallGraphs.CommonConcentration
import HadwigerConstant.SmallGraphs.SurvivingCopyLaw
import HadwigerConstant.Arithmetic.SmallGraphStageParameters

/-!
# Full concentration estimate for the actual small-graph stages

This is paper `sg:concentration`, for its concrete finite independent sample
laws and an exactly equivalent finite uniform allocation law. The number of
copies can be any number at most `q_j`. The stage constants, rounded sample
count and rounded sample-size bound are the actual manuscript parameters.
-/

namespace HadwigerConstant.SmallGraphs

open Graph Probability Arithmetic.SmallGraphConcentration Arithmetic.SmallGraphStageParameters
open scoped Classical

noncomputable section

universe u

variable {V : Type u} [Fintype V] [DecidableEq V]

/-- The three basic observables listed in paper `sg:concentration`. -/
inductive BasicObservable (m : ℕ) where
  | copySize (i : Fin m)
  | unionSize
  | fractional (i : Fin m)

/-- The actual value of a listed observable in the independent sample
experiment of paper `sg:concentration`. -/
def basicObservableValue (G : SimpleGraph V) {p : PMF (Finset V)} {m N : ℕ}
    (E : Fin N → Finset V) (P : Finset V) (Z : BasicObservable m)
    (a : Samples p m N) : ℝ :=
  match Z with
  | .copySize i => (copyVertices E P i a).card
  | .unionSize => (unionVertices E P a).card
  | .fractional i => fractionalChromaticNumber
      (G.induce ((copyVertices E P i a : Finset V) : Set V))

/-- Paper `sg:concentration`, for every one of its three listed basic
observables and every real deviation parameter at least the fixed `δ`. -/
theorem basic_concentration (G : SimpleGraph V) (p : PMF (Finset V))
    {t n δ' : ℝ} (ht : 0 < t) (hu : 740 ≤ Real.log t)
    (hn1 : 1 ≤ n) (hn : n ≤ t ^ (6 / 5 : ℝ)) (j m : ℕ)
    (hmq : m ≤ stageQ j) (hr : t / (10000 * Real.log t) ≤ stageR j t)
    (hδ : deviation ≤ δ')
    (hp : ∀ I ∈ p.support, I.card ≤ stageSigma j t n)
    (E : Fin (stageN j t) → Finset V) (P : Finset V) (Z : BasicObservable m) :
    ((sampleLaw p m (stageN j t)).toOuterMeasure
      {a | δ' * stageR j t ≤ |basicObservableValue G E P Z a -
        expect (sampleLaw p m (stageN j t)) (basicObservableValue G E P Z)|}).toReal ≤
      2 * Real.exp (-t ^ (1 / 3 : ℝ)) := by
  have hs : 0 ≤ δ' * stageR j t := by
    have hδ0 : 0 ≤ deviation := by norm_num [deviation]
    exact mul_nonneg (hδ0.trans hδ) (stageR_pos ht j).le
  have hfactor := stage_tail_factor_le ht hu hn1 hn j (stageQ j) (one_le_stageQ j)
    le_rfl hr hδ
  cases Z with
  | copySize i =>
      exact (size_concentration_common hmq (copyVertices E P i) (stageSigma j t n)
        (copyVertices_bounded E P i _ hp) _ hs).trans hfactor
  | unionSize =>
      exact (size_concentration_common hmq (unionVertices E P) (stageSigma j t n)
        (unionVertices_bounded E P _ hp) _ hs).trans hfactor
  | fractional i =>
      exact (fractional_concentration_common G hmq (copyVertices E P i) (stageSigma j t n)
        (copyVertices_bounded E P i _ hp) _ hs).trans hfactor

/-- The listed observables viewed directly on the independent surviving
sets, without retaining the underlying independent-set samples. -/
def basicObservableOnCopies (G : SimpleGraph V) (P : Finset V) {m : ℕ}
    (Z : BasicObservable m) (W : Fin m → Finset V) : ℝ :=
  match Z with
  | .copySize i => (P ∩ W i).card
  | .unionSize => (P ∩ Finset.univ.biUnion W).card
  | .fractional i => fractionalChromaticNumber (G.induce ((P ∩ W i : Finset V) : Set V))

/-- The sample and surviving-set descriptions give the very same
observable in paper `sg:concentration`. -/
theorem basicObservableValue_eq (G : SimpleGraph V) {p : PMF (Finset V)} {m N : ℕ}
    (E : Fin N → Finset V) (P : Finset V) (Z : BasicObservable m) (a : Samples p m N) :
    basicObservableValue G E P Z a = basicObservableOnCopies G P Z (survivingCopies E a) := by
  cases Z <;> rfl

/-- Paper `sg:concentration` directly on the native product law of its
independent surviving sets, with their actual expectation centre. -/
theorem basic_concentration_copies (G : SimpleGraph V) (p : PMF (Finset V))
    {t n δ' : ℝ} (ht : 0 < t) (hu : 740 ≤ Real.log t)
    (hn1 : 1 ≤ n) (hn : n ≤ t ^ (6 / 5 : ℝ)) (j m : ℕ)
    (hmq : m ≤ stageQ j) (hr : t / (10000 * Real.log t) ≤ stageR j t)
    (hδ : deviation ≤ δ')
    (hp : ∀ I ∈ p.support, I.card ≤ stageSigma j t n)
    (E : Fin (stageN j t) → Finset V) (P : Finset V) (Z : BasicObservable m) :
    ((productPMF (fun _ : Fin m => survivingCopyLaw p E)).toOuterMeasure
      {W | δ' * stageR j t ≤ |basicObservableOnCopies G P Z W -
        expect (productPMF (fun _ : Fin m => survivingCopyLaw p E))
          (basicObservableOnCopies G P Z)|}).toReal ≤ 2 * Real.exp (-t ^ (1 / 3 : ℝ)) := by
  rw [← sampleLaw_map_survivingCopies p m E, PMF.toOuterMeasure_map_apply, expect_map]
  have hf : (fun a : Samples p m (stageN j t) =>
      basicObservableOnCopies G P Z (survivingCopies E a)) = basicObservableValue G E P Z := by
    funext a
    exact (basicObservableValue_eq G E P Z a).symm
  change ((sampleLaw p m (stageN j t)).toOuterMeasure
    {a | δ' * stageR j t ≤ |(fun a => basicObservableOnCopies G P Z (survivingCopies E a)) a -
      expect (sampleLaw p m (stageN j t))
        (fun a => basicObservableOnCopies G P Z (survivingCopies E a))|}).toReal ≤ _
  rw [hf]
  exact basic_concentration G p ht hu hn1 hn j m hmq hr hδ hp E P Z

omit [DecidableEq V] in
/-- The elementary graph-order budget required by the allocation argument
of paper `sg:concentration`, derived from the actual rounded parameters. -/
theorem stage_vertex_order_budget {t n : ℝ} (ht : 0 < t) (hn1 : 1 ≤ n)
    (hcard : (Fintype.card V : ℝ) ≤ n) (j m : ℕ) (hm : 1 ≤ m) :
    (Fintype.card V : ℝ) ≤ (m : ℝ) * stageN j t * (stageSigma j t n : ℝ) ^ 2 := by
  apply vertex_order_budget m (stageN j t) (stageSigma j t n) n (stageR j t) hcard
    (n_le_stageR_mul_stageSigma ht (show 0 ≤ n by linarith) j) (stageR_pos ht j).le
    (stageR_le_stageN ht j) (stageSigma_pos ht hn1 j) hm

/-- Paper `sg:concentration`, for the original allocation experiment
conditioned on a specified copy at any positive-probability value.
The weighting is fixed after that specified set and before all remaining
independent samples and allocation seeds. -/
theorem allocation_concentration (p : PMF (Finset V))
    {t n δ' : ℝ} (ht : 0 < t) (hu : 740 ≤ Real.log t)
    (hn1 : 1 ≤ n) (hn : n ≤ t ^ (6 / 5 : ℝ))
    (hcard : (Fintype.card V : ℝ) ≤ n) (j m : ℕ)
    (hmq : m ≤ stageQ j) (hr : t / (10000 * Real.log t) ≤ stageR j t)
    (hδ : deviation ≤ δ')
    (hp : ∀ I ∈ p.support, I.card ≤ stageSigma j t n)
    (i : Fin m) (E : Fin (stageN j t) → Finset V) (fixed : Finset V)
    (hfixed : (copyLaw p (stageN j t)).map (copySurviving E) fixed ≠ 0)
    (w : V → ℝ) (hw : ∀ v, w v ∈ Set.Icc 0 1) :
    ((originalAllocationConditional p i E fixed hfixed).toOuterMeasure
      {a | δ' * stageR j t ≤ |originalAllocationWeight i E Finset.univ w a -
        expect (originalAllocationConditional p i E fixed hfixed)
          (originalAllocationWeight i E Finset.univ w)|}).toReal ≤
      2 * Real.exp (-t ^ (1 / 3 : ℝ)) := by
  have hm : 1 ≤ m := by have hi := i.isLt; omega
  have hs : 0 ≤ δ' * stageR j t := by
    have hδ0 : 0 ≤ deviation := by norm_num [deviation]
    exact mul_nonneg (hδ0.trans hδ) (stageR_pos ht j).le
  exact (original_conditional_allocation_concentration p i E fixed hfixed Finset.univ w hw
    (stageSigma j t n) hp (stage_vertex_order_budget ht hn1 hcard j m hm) _ hs).trans
    (stage_tail_factor_le ht hu hn1 hn j m hm hmq hr hδ)

end

end HadwigerConstant.SmallGraphs
