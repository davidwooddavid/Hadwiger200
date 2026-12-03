import HadwigerConstant.SmallGraphs.Localisation
import HadwigerConstant.SmallGraphs.StageSurvival

/-!
# Localisation with every actual-stage prerequisite discharged

This is paper `sg:localisation` for the actual stage parameters. The support
size and exact sampling marginals are the previously verified `sg:sampling`
outputs, and eligible-bin coverage is the hypothesis of `sg:thinning`.
No survival estimate, local-rate inequality or probability bound is assumed.
Nguyen's separately defined extraction proposition remains explicitly passed.
-/

namespace HadwigerConstant.SmallGraphs

open Graph Probability Arithmetic.SmallGraphConcentration Arithmetic.SmallGraphCoefficient
open Arithmetic.SmallGraphStageParameters Arithmetic.SmallGraphLocalRates Arithmetic.SmallGraphSurvivalBudget
open scoped Classical

noncomputable section

universe u

/-- The stage ratio `τ` multiplies the current bound to the exact next bound. -/
theorem stageTau_mul_stageR (j : ℕ) (t : ℝ) :
    stageTau j * stageR j t = stageR (j + 1) t := by
  rcases j with _ | _ | j
  · norm_num [stageTau, stageR, tauZero]
    ring
  · norm_num [stageTau, stageR, tauOne]
    field_simp [(by norm_num [rhoOne] : rhoOne ≠ 0)]
  · change stageTau (j + 2) * stageR (j + 2) t = stageR (j + 3) t
    simp only [stageTau, stageR, show j + 2 ≠ 0 by omega, if_false,
      show j + 2 ≠ 1 by omega, show j + 3 ≠ 0 by omega, show j + 3 ≠ 1 by omega,
      show j + 2 - 2 = j by omega, show j + 3 - 2 = j + 1 by omega, tauLater, pow_succ]
    ring

variable {V : Type u} [Fintype V] [DecidableEq V]

/-- Paper `sg:localisation` with the actual sample count, connectivity
ceiling and local-rate entries, conditional only on the named external
Nguyen theorem and the stated failed-thinning premise. -/
theorem localisation_actual_stage (hNguyen : NguyenExtraction.{u}) (G : SimpleGraph V)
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
  have hrates := stage_local_rates j
  apply localisation hNguyen G p ht hu hn1 hn hcard j (stageK j t) hr hp E
    (stageTheta j) (stageXi j) (stageTau j) (stageSurvivalBound j t)
    (by dsimp [stageSurvivalBound]; positivity)
    (stage_survival_bound p ht hu j hr E hmarginal hcover)
    (stageK_mul_survival_le ht hu j) hrates.1 hrates.2.1 hrates.2.2
  intro W hW
  rw [stageTau_mul_stageR]
  exact hwhole W hW

end

end HadwigerConstant.SmallGraphs
