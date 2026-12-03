import HadwigerConstant.SmallGraphs.ThinningFromPMF
import HadwigerConstant.Arithmetic.SmallGraphUnionBounds
import HadwigerConstant.Graph.Sampling

/-!
# The complete thinning lemma

This is paper `sg:thinning`. The sampled independent sets are obtained from
the checked bounded exact-marginal law. The actual simultaneous private and
complement events contradict the absence of a clique minor, with their failure
probabilities bounded by the exact numerical union estimate. Finally, membership
in the image law supplies the original independent sets that give the survivor.
-/

namespace HadwigerConstant.SmallGraphs

open Graph Probability Arithmetic.SmallGraphStageParameters
open Arithmetic.SmallGraphUnionBounds
open scoped Classical

noncomputable section

universe u

variable {V : Type u} [Fintype V]

/-- The actual sampling law has a supported outcome satisfying the target
fractional bound. All numerical and graph-theoretic inputs are discharged. -/
theorem thinning_support_actual_stage (G : SimpleGraph V) (p : PMF (Finset V))
    {t : ℕ} {n : ℝ} (ht : 0 < (t : ℝ)) (hu : 740 ≤ Real.log (t : ℝ))
    (hn1 : 1 ≤ n) (hn : n ≤ (t : ℝ) ^ (6 / 5 : ℝ))
    (hcard : (Fintype.card V : ℝ) ≤ n) (j : ℕ)
    (hr : (t : ℝ) / (10000 * Real.log (t : ℝ)) ≤ stageR j t)
    (hp : ∀ I ∈ p.support, I.card ≤ stageSigma j t n)
    (hmarginal : ∀ v, (p.toOuterMeasure {I | v ∈ I}).toReal =
      1 / ((1 + 1 / (1000000 : ℝ)) * stageR j t))
    (E : Fin (stageN j t) → Finset V)
    (hcover : ∀ v, (stageN j t : ℝ) / 1000000 ≤ eligibleCount E v)
    (hNo : ¬ HasCliqueMinor G t) :
    ∃ W ∈ (survivingCopyLaw p E).support,
      fractionalChromaticNumber (G.induce (W : Set V)) ≤ stageR (j + 1) t := by
  apply thinning_support_of_failure_budget G p ht hu hn1 hn hcard j hr hp hmarginal E hcover hNo
  have h := stage_union_bounds ht hu hn1 hn j hr
  have hextra : 0 ≤ 2 * (2*n^2 + 1) * Real.exp (-(t : ℝ) ^ (1 / 3 : ℝ)) := by positivity
  nlinarith

/-- Paper `sg:thinning`, including the exact sample count, sample-size bound,
eligible sets, and fractional chromatic number of the literal surviving set. -/
theorem thinning (G : SimpleGraph V) {t : ℕ} {n : ℝ}
    (ht : 0 < (t : ℝ)) (hu : 740 ≤ Real.log (t : ℝ))
    (hn1 : 1 ≤ n) (hn : n ≤ (t : ℝ) ^ (6 / 5 : ℝ))
    (hcard : (Fintype.card V : ℝ) ≤ n) (j : ℕ)
    (hr : (t : ℝ) / (10000 * Real.log (t : ℝ)) ≤ stageR j t)
    (hhad : hadwigerNumber G < t) (hχ : fractionalChromaticNumber G ≤ stageR j t)
    (E : Fin (stageN j t) → Finset V)
    (hcover : ∀ v, (stageN j t : ℝ) / 1000000 ≤ eligibleCount E v) :
    ∃ I : Fin (stageN j t) → Finset V,
      (∀ k, G.IsIndepSet (I k : Set V) ∧ (I k).card ≤ stageSigma j t n) ∧
      fractionalChromaticNumber (G.induce (survivingSet E I : Set V)) ≤ stageR (j + 1) t := by
  have hr1 : 1 ≤ stageR j (t : ℝ) := (by norm_num : (1 : ℝ) ≤ 2).trans
    (two_le_stageR ht hu j hr)
  obtain ⟨p, hp, hmarginal⟩ := exists_bounded_pmf_exact_marginals n (stageR j (t : ℝ))
    1000000 hn1 hr1 (by norm_num) hcard hχ
  have hNo : ¬ HasCliqueMinor G t := (noCliqueMinor_iff_hadwigerNumber_lt G).mpr hhad
  obtain ⟨W, hW, hχW⟩ := thinning_support_actual_stage G p ht hu hn1 hn hcard j hr
    (fun I hI => (hp I hI).2) hmarginal E hcover hNo
  change W ∈ ((copyLaw p (stageN j t)).map (copySurviving E)).support at hW
  obtain ⟨a, _, ha⟩ := (PMF.mem_support_map_iff _ _ _).mp hW
  refine ⟨(fun k => (a k).val), ?_, ?_⟩
  · intro k
    exact hp (a k).val (a k).property
  · have ha' : survivingSet E (fun k => (a k).val) = W := ha
    rw [ha']
    exact hχW

end

end HadwigerConstant.SmallGraphs
