import HadwigerConstant.SmallGraphs.LocalisationProbability
import HadwigerConstant.SmallGraphs.SingleCopyConcentration
import HadwigerConstant.Arithmetic.LocalisationUnion

/-!
# Localisation to one pre-sampling highly connected induced subgraph

This implements paper `sg:localisation` with the actual stage sampling law.
The survival bound and the four numerical parameter relations are the
upstream stage hypotheses stated immediately before that lemma. The complete
concentration, positive-outcome, decomposition, blow-up and descent arguments
are supplied by checked proofs. Nguyen extraction remains an explicit named
external proposition input, rather than an axiom.
-/

namespace HadwigerConstant.SmallGraphs

open Graph Probability Arithmetic.SmallGraphConcentration Arithmetic.SmallGraphStageParameters
open Arithmetic.LocalisationUnion
open scoped Classical

noncomputable section

universe u

variable {V : Type u} [Fintype V] [DecidableEq V]

/-- Paper `sg:localisation` under the exact actual stage sampling law and
the numerical stage relations established upstream of that statement. -/
theorem localisation (hNguyen : NguyenExtraction.{u}) (G : SimpleGraph V)
    (p : PMF (Finset V)) {t n : ℝ} (ht : 0 < t) (hu : 740 ≤ Real.log t)
    (hn1 : 1 ≤ n) (hn : n ≤ t ^ (6 / 5 : ℝ))
    (hcard : (Fintype.card V : ℝ) ≤ n) (j k : ℕ)
    (hr : t / (10000 * Real.log t) ≤ stageR j t)
    (hp : ∀ I ∈ p.support, I.card ≤ stageSigma j t n)
    (E : Fin (stageN j t) → Finset V) (θ ξ τ π : ℝ) (hπ : 0 ≤ π)
    (hsurvival : ∀ v, ((survivingCopyLaw p E).toOuterMeasure {W | v ∈ W}).toReal ≤ π)
    (hkp : (k : ℝ) * π ≤ θ * stageR j t) (hθξ : θ < ξ)
    (hthreshold : (49 / 16 : ℝ) * (θ + deviation) < τ)
    (hgap : ξ + 4 * deviation < τ - 2 * θ)
    (hwhole : ∀ W ∈ (survivingCopyLaw p E).support,
      τ * stageR j t < fractionalChromaticNumber (G.induce (W : Set V))) :
    ∃ H : Finset V, VertexConnected (G.induce (H : Set V)) k ∧
      ξ * stageR j t < expect (survivingCopyLaw p E) (fun W =>
        fractionalChromaticNumber (G.induce ((H ∩ W : Finset V) : Set V))) := by
  apply localisation_of_concentration hNguyen G (survivingCopyLaw p E) k
    (stageR j t) θ ξ τ deviation π (2 * Real.exp (-t ^ (1 / 3 : ℝ)))
    (stageR_pos ht j) (by norm_num [deviation]) hπ (by positivity) hsurvival hkp hθξ
    hthreshold hgap
  · intro X
    exact single_copy_size_concentration G p ht hu hn1 hn j hr le_rfl hp E X
  · intro X
    exact single_copy_fractional_concentration G p ht hu hn1 hn j hr le_rfl hp E X
  · have hlocal := localisation_failure_budget_lt_one ht hu (show 0 ≤ n by linarith) hn
    have hcard0 : (0 : ℝ) ≤ Fintype.card V := Nat.cast_nonneg _
    have hscale : (2 * (Fintype.card V : ℝ) ^ 2 + 1) *
        (2 * Real.exp (-t ^ (1 / 3 : ℝ))) ≤
        2 * (2 * n ^ 2 + 1) * Real.exp (-t ^ (1 / 3 : ℝ)) := by
      have hc : 2 * (Fintype.card V : ℝ) ^ 2 + 1 ≤ 2 * n ^ 2 + 1 := by gcongr
      nlinarith [mul_le_mul_of_nonneg_right hc (Real.exp_pos (-t ^ (1 / 3 : ℝ))).le]
    exact hscale.trans_lt hlocal
  · exact hwhole

end

end HadwigerConstant.SmallGraphs
