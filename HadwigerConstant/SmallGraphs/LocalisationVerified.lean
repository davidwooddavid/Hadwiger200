import HadwigerConstant.SmallGraphs.LocalisationActualStage
import HadwigerConstant.Nguyen.ExtractionTheorem

/-!
# Unconditional actual-stage localisation

The exact Nguyen49/16 theorem is now proved from its templates, actual
colouring reductions and ranked palettes. This wrapper therefore has no
external extraction premise. All remaining assumptions are the actual
sampling outputs, stage hypotheses and failed-thinning hypothesis in the
paper's Lemma5.6.
-/

namespace HadwigerConstant.SmallGraphs
open Graph Probability Arithmetic.SmallGraphConcentration Arithmetic.SmallGraphCoefficient
open Arithmetic.SmallGraphStageParameters Arithmetic.SmallGraphLocalRates Arithmetic.SmallGraphSurvivalBudget
open scoped Classical
noncomputable section
universe u
variable {V : Type u} [Fintype V] [DecidableEq V]

/-- Paper sg:localisation with the actual stage parameters and every
upstream graph-extraction premise discharged. -/
theorem localisation_actual_stage_verified (G : SimpleGraph V)
    (p : PMF (Finset V)) {t n : ℝ} (ht : 0 < t) (hu : 740 ≤ Real.log t)
    (hn1 : 1 ≤ n) (hn : n ≤ t ^ (6 / 5 : ℝ))
    (hcard : (Fintype.card V : ℝ) ≤ n) (j : ℕ)
    (hr : t / (10000 * Real.log t) ≤ stageR j t)
    (hp : ∀ I ∈ p.support, I.card ≤ stageSigma j t n)
    (hmarginal : ∀ v, (p.toOuterMeasure {I | v ∈ I}).toReal =
      1 / ((1 + 1 / (1000000 : ℝ)) * stageR j t))
    (E : Fin (stageN j t) → Finset V)
    (hcover : ∀ v, (stageN j t : ℝ) / 1000000 ≤ eligibleCount E v)
    (hwhole : ∀ W ∈ (survivingCopyLaw p E).support,
      stageR (j + 1) t < fractionalChromaticNumber (G.induce (W : Set V))) :
    ∃ H : Finset V, VertexConnected (G.induce (H : Set V)) (stageK j t) ∧
      stageXi j * stageR j t < expect (survivingCopyLaw p E) (fun W =>
        fractionalChromaticNumber (G.induce ((H ∩ W : Finset V) : Set V))) := by
  exact localisation_actual_stage Nguyen.nguyen_extraction G p ht hu hn1 hn hcard j hr hp hmarginal E hcover hwhole

end
end HadwigerConstant.SmallGraphs
