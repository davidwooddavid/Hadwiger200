import HadwigerConstant.SmallGraphs.PrivateUnion
import HadwigerConstant.Probability.EventComplement

/-! # Full actual-stage private fractional conclusion -/

namespace HadwigerConstant.SmallGraphs
open Graph Probability Arithmetic.SmallGraphConcentration Arithmetic.SmallGraphStageParameters
open Arithmetic.SmallGraphLocalRates Arithmetic.SmallGraphPrivateRates
open scoped Classical
noncomputable section
universe u
variable {V : Type u} [Fintype V] [DecidableEq V]

/-- The fractional conclusion of paper sg:private, under the actual
independent-copy/seed experiment and every actual-stage hypothesis. -/
theorem private_fractional_failure_actual_stage (G : SimpleGraph V) (p : PMF (Finset V))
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
    ((privateJointLaw (survivingCopyLaw p E) (stageQ j)).toOuterMeasure
      {out | ∃ i, fractionalChromaticNumber
        (G.induce ((privateSet H out.1 out.2 i : Finset V) : Set V)) ≤
          (stageZeta j * (stageXi j - deviation) - deviation) * stageR j t}).toReal ≤
      4 * (stageQ j : ℝ) * Real.exp (-t ^ (1 / 3 : ℝ)) := by
  have h := private_fractional_failure_union G (survivingCopyLaw p E) H (stageQ j)
    ((stageXi j - deviation) * stageR j t)
    ((stageZeta j * (stageXi j - deviation) - deviation) * stageR j t)
    (2 * Real.exp (-t ^ (1 / 3 : ℝ))) (by positivity)
    (fun i => private_typical_failure G p ht hu hn1 hn j hr hp E H hmean i)
    (fun i fixed hfixed htypical => private_native_fractional_failure G p ht hu hn1 hn hcard j hr hp
      E hmarginal hcover i H fixed hfixed htypical)
  convert h using 1; ring

/-- The exact high-probability fractional conclusion of sg:private. -/
theorem private_fractional_success_actual_stage (G : SimpleGraph V) (p : PMF (Finset V))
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
        {out | ∀ i, (stageZeta j * (stageXi j - deviation) - deviation) * stageR j t <
          fractionalChromaticNumber
            (G.induce ((privateSet H out.1 out.2 i : Finset V) : Set V))}).toReal := by
  have hbad := private_fractional_failure_actual_stage G p ht hu hn1 hn hcard j hr hp E hmarginal hcover H hmean
  let Bad := {out : (Fin (stageQ j) → Finset V) × Seeds V (stageQ j) | ∃ i,
    fractionalChromaticNumber (G.induce ((privateSet H out.1 out.2 i : Finset V) : Set V)) ≤
      (stageZeta j * (stageXi j - deviation) - deviation) * stageR j t}
  have hset : {out : (Fin (stageQ j) → Finset V) × Seeds V (stageQ j) | ∀ i,
      (stageZeta j * (stageXi j - deviation) - deviation) * stageR j t <
        fractionalChromaticNumber (G.induce ((privateSet H out.1 out.2 i : Finset V) : Set V))} = Badᶜ := by
    ext out
    simp only [Bad, Set.mem_setOf_eq, Set.mem_compl_iff, not_exists, not_le]
  rw [hset, event_complement_probability]
  linarith

end
end HadwigerConstant.SmallGraphs
