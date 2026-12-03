import HadwigerConstant.SmallGraphs.LocalisationVerified
import HadwigerConstant.SmallGraphs.Private
import HadwigerConstant.SmallGraphs.Complement
import HadwigerConstant.SmallGraphs.OutcomeClique
import HadwigerConstant.Probability.SuccessIntersection

/-! # The full thinning implication for the actual sampling PMF -/

namespace HadwigerConstant.SmallGraphs
open Graph Probability Arithmetic.SmallGraphConcentration Arithmetic.SmallGraphStageParameters
open Arithmetic.SmallGraphLocalRates Arithmetic.SmallGraphPrivateRates
open scoped Classical
noncomputable section
universe u
variable {V : Type u} [Fintype V]

/-- The complete actual-law argument of sg:thinning. The one numerical
failure-budget inequality is isolated here and discharged by the separate
actual-stage union-bound calculation. -/
theorem thinning_support_of_failure_budget (G : SimpleGraph V) (p : PMF (Finset V))
    {t : ℕ} {n : ℝ} (ht : 0 < (t : ℝ)) (hu : 740 ≤ Real.log (t : ℝ))
    (hn1 : 1 ≤ n) (hn : n ≤ (t : ℝ) ^ (6 / 5 : ℝ)) (hcard : (Fintype.card V : ℝ) ≤ n)
    (j : ℕ) (hr : (t : ℝ) / (10000 * Real.log (t : ℝ)) ≤ stageR j t)
    (hp : ∀ I ∈ p.support, I.card ≤ stageSigma j t n)
    (hmarginal : ∀ v, (p.toOuterMeasure {I | v ∈ I}).toReal =
      1 / ((1 + 1 / (1000000 : ℝ)) * stageR j t))
    (E : Fin (stageN j t) → Finset V)
    (hcover : ∀ v, (stageN j t : ℝ) / 1000000 ≤ eligibleCount E v)
    (hNo : ¬ HasCliqueMinor G t)
    (hBudget : (4 * (stageQ j : ℝ) + 2 * (n + 1) ^ (cutSampleCount n (stageK j t) + 2)) *
      Real.exp (-(t : ℝ) ^ (1 / 3 : ℝ)) < 1) :
    ∃ W ∈ (survivingCopyLaw p E).support,
      fractionalChromaticNumber (G.induce (W : Set V)) ≤ stageR (j + 1) t := by
  by_contra hnot
  have hWhole : ∀ W ∈ (survivingCopyLaw p E).support,
      stageR (j + 1) t < fractionalChromaticNumber (G.induce (W : Set V)) := by
    intro W hW
    exact lt_of_not_ge (fun h => hnot ⟨W, hW, h⟩)
  obtain ⟨H, hH, hMean⟩ := localisation_actual_stage_verified G p ht hu hn1 hn hcard j hr hp
    hmarginal E hcover hWhole
  let Joint := privateJointLaw (survivingCopyLaw p E) (stageQ j)
  let Priv : Set ((Fin (stageQ j) → Finset V) × Seeds V (stageQ j)) :=
    {out | ∀ i, ((stageZeta j * (stageXi j - deviation) - deviation) * stageR j t <
        fractionalChromaticNumber (G.induce ((privateSet H out.1 out.2 i : Finset V) : Set V))) ∧
      HasCliqueMinor (G.induce ((privateSet H out.1 out.2 i : Finset V) : Set V))
        ((stageD j + 1) * stageNu j t)}
  let Comp : Set (Fin (stageQ j) → Finset V) :=
    {W | (∀ v ∈ H, stageEta j * stageK j t ≤
        (((H \ Finset.univ.biUnion W).filter (G.Adj v)).card : ℝ)) ∧
      VertexConnected (G.induce ((H \ Finset.univ.biUnion W : Finset V) : Set V)) (stageK j t / 5)}
  have hPriv : 1 - 4 * (stageQ j : ℝ) * Real.exp (-(t : ℝ) ^ (1 / 3 : ℝ)) ≤
      (Joint.toOuterMeasure Priv).toReal :=
    private_sets_success_actual_stage G p ht hu hn1 hn hcard j hr hp E hmarginal hcover H hMean
  have hComp : 1 - 2 * (n + 1) ^ (cutSampleCount n (stageK j t) + 2) *
      Real.exp (-(t : ℝ) ^ (1 / 3 : ℝ)) ≤ (Joint.toOuterMeasure (Prod.fst ⁻¹' Comp)).toReal := by
    have h := complement_success_actual_stage G p ht hu hn1 hn hcard j hr hp E hmarginal hcover H hH
    have he := pair_first_event_probability
      (productPMF (fun _ : Fin (stageQ j) => survivingCopyLaw p E)) (seedLaw V (stageQ j)) Comp
    change _ ≤ ((pairPMF (productPMF (fun _ : Fin (stageQ j) => survivingCopyLaw p E))
      (seedLaw V (stageQ j))).toOuterMeasure (Prod.fst ⁻¹' Comp)).toReal
    calc
      _ ≤ ((productPMF (fun _ : Fin (stageQ j) => survivingCopyLaw p E)).toOuterMeasure
          Comp).toReal := h
      _ = _ := by
        symm
        convert he using 1
        congr!
  have hsum : 1 < (Joint.toOuterMeasure Priv).toReal +
      (Joint.toOuterMeasure (Prod.fst ⁻¹' Comp)).toReal := by nlinarith
  obtain ⟨out, _, hPrivOut, hCompOut⟩ := exists_support_inter_of_probability_sum Joint Priv
    (Prod.fst ⁻¹' Comp) hsum
  exact hNo (clique_minor_of_private_complement G ht hu j hr H out.1 out.2
    (fun i => (hPrivOut i).2) hCompOut.1 hCompOut.2)

end
end HadwigerConstant.SmallGraphs
