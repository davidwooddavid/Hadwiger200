import HadwigerConstant.SmallGraphs.Survival
import HadwigerConstant.Arithmetic.SmallGraphSurvivalBudget

/-!
# Survival from the actual stage's sampling and eligible coverage

The input marginals are exactly those supplied by paper `sg:sampling` with
K=1000000. Every vertex is eligible in at least N/φ bins, where φ=1000000.
The output is the actual common `p` from `sg:survival`, without any assumed
survival law or omitted dependence on the original independent samples.
-/

namespace HadwigerConstant.SmallGraphs

open Graph Probability Arithmetic.SmallGraphConcentration Arithmetic.SmallGraphStageParameters
open Arithmetic.SmallGraphLocalRates Arithmetic.SmallGraphSurvivalBudget
open scoped Classical

noncomputable section

universe u

variable {V : Type u} [Fintype V] [DecidableEq V]

/-- The paper's actual sampling marginals and eligible-bin coverage imply
its common single-vertex exponential survival bound. -/
theorem stage_survival_bound (p : PMF (Finset V)) {t : ℝ}
    (ht : 0 < t) (hu : 740 ≤ Real.log t) (j : ℕ)
    (hr : t / (10000 * Real.log t) ≤ stageR j t)
    (E : Fin (stageN j t) → Finset V)
    (hmarginal : ∀ v, (p.toOuterMeasure {I | v ∈ I}).toReal =
      1 / ((1 + 1 / (1000000 : ℝ)) * stageR j t))
    (hcover : ∀ v, (stageN j t : ℝ) / 1000000 ≤ eligibleCount E v) (v : V) :
    ((survivingCopyLaw p E).toOuterMeasure {W | v ∈ W}).toReal ≤ stageSurvivalBound j t := by
  have hR := stageR_pos ht j
  have hR2 := two_le_stageR ht hu j hr
  let s : ℝ := 1 / ((1 + 1 / (1000000 : ℝ)) * stageR j t)
  have hs0 : 0 ≤ s := by dsimp [s]; positivity
  have hs1 : s ≤ 1 := by
    dsimp [s]
    apply (div_le_one (by positivity : 0 < (1 + 1 / (1000000 : ℝ)) * stageR j t)).mpr
    nlinarith
  apply (survivingCopy_probability_le_exp p E v s 1000000 hs0 hs1
    (by norm_num) (hmarginal v) (hcover v)).trans_eq
  dsimp [s, stageSurvivalBound]
  congr 1
  field_simp
  ring

end

end HadwigerConstant.SmallGraphs
