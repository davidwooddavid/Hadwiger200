import HadwigerConstant.SmallGraphs.PrivateFractional
import HadwigerConstant.Probability.EventComplement
import HadwigerConstant.ReedSeymour.Bound
import HadwigerConstant.Arithmetic.SmallGraphPrivateOrder

/-! # Full actual-stage private fractional conclusion -/

namespace HadwigerConstant.SmallGraphs
open Graph Probability Arithmetic.SmallGraphConcentration Arithmetic.SmallGraphStageParameters
open Arithmetic.SmallGraphLocalRates Arithmetic.SmallGraphPrivateRates
open scoped Classical
noncomputable section
universe u
variable {V : Type u} [Fintype V] [DecidableEq V]

/-- The exact Reed--Seymour theorem and the manuscript's strict rational
margin give the actual prescribed private clique model, including nu's ceiling. -/
theorem private_fractional_implies_minor (F : SimpleGraph V) {t : ℝ}
    (ht : 0 < t) (hu : 740 ≤ Real.log t) (j : ℕ)
    (hr : t / (10000 * Real.log t) ≤ stageR j t)
    (hF : (stageZeta j * (stageXi j - deviation) - deviation) * stageR j t <
      fractionalChromaticNumber F) :
    HasCliqueMinor F ((stageD j + 1) * stageNu j t) := by
  have hRS := fractionalChromaticNumber_le_two_mul_hadwigerNumber F
  have hmargin := mul_lt_mul_of_pos_right (private_fractional_margin j) (stageR_pos ht j)
  have horder := private_order_lt ht hu j hr
  have hδ : 0 < deviation * stageR j t := by
    have hR := stageR_pos ht j
    norm_num [deviation]
    positivity
  apply (hasCliqueMinor_iff_le_hadwigerNumber F).mpr
  have hn : ((((stageD j + 1) * stageNu j t : ℕ) : ℝ)) < (hadwigerNumber F : ℝ) := by
    nlinarith
  exact_mod_cast hn.le

/-- Full paper sg:private, under its literal copy and allocation experiment. -/
theorem private_sets_success_actual_stage (G : SimpleGraph V) (p : PMF (Finset V))
    {t n : ℝ} (ht : 0 < t) (hu : 740 ≤ Real.log t) (hn1 : 1 ≤ n)
    (hn : n ≤ t ^ (6 / 5 : ℝ)) (hcard : (Fintype.card V : ℝ) ≤ n) (j : ℕ)
    (hr : t / (10000 * Real.log t) ≤ stageR j t)
    (hp : ∀ I ∈ p.support, I.card ≤ stageSigma j t n)
    (E : Fin (stageN j t) → Finset V)
    (hmarginal : ∀ v, (p.toOuterMeasure {I | v ∈ I}).toReal =
      1 / ((1 + 1 / (1000000 : ℝ)) * stageR j t))
    (hcover : ∀ v, (stageN j t : ℝ) / 1000000 ≤ eligibleCount E v)
    (H : Finset V)
    (hmean : stageXi j * stageR j t < expect (survivingCopyLaw p E) (fun W =>
      fractionalChromaticNumber (G.induce ((H ∩ W : Finset V) : Set V)))) :
    1 - 4 * (stageQ j : ℝ) * Real.exp (-t ^ (1 / 3 : ℝ)) ≤
      ((privateJointLaw (survivingCopyLaw p E) (stageQ j)).toOuterMeasure
        {out | ∀ i, ((stageZeta j * (stageXi j - deviation) - deviation) * stageR j t <
          fractionalChromaticNumber
            (G.induce ((privateSet H out.1 out.2 i : Finset V) : Set V))) ∧
          HasCliqueMinor (G.induce ((privateSet H out.1 out.2 i : Finset V) : Set V))
            ((stageD j + 1) * stageNu j t)}).toReal := by
  have hset : {out : (Fin (stageQ j) → Finset V) × Seeds V (stageQ j) | ∀ i,
      ((stageZeta j * (stageXi j - deviation) - deviation) * stageR j t <
        fractionalChromaticNumber (G.induce ((privateSet H out.1 out.2 i : Finset V) : Set V))) ∧
      HasCliqueMinor (G.induce ((privateSet H out.1 out.2 i : Finset V) : Set V))
        ((stageD j + 1) * stageNu j t)} =
      {out | ∀ i, (stageZeta j * (stageXi j - deviation) - deviation) * stageR j t <
        fractionalChromaticNumber (G.induce ((privateSet H out.1 out.2 i : Finset V) : Set V))} := by
    ext out
    constructor
    · intro h i
      exact (h i).1
    · intro h i
      exact ⟨h i, private_fractional_implies_minor _ ht hu j hr (h i)⟩
  rw [hset]
  exact private_fractional_success_actual_stage G p ht hu hn1 hn hcard j hr hp E
    hmarginal hcover H hmean

end
end HadwigerConstant.SmallGraphs
