import HadwigerConstant.Probability.IIDUnion
import HadwigerConstant.SmallGraphs.Concentration
import HadwigerConstant.SmallGraphs.StageSurvival
import HadwigerConstant.Arithmetic.SmallGraphComplementRates

/-! # The exact union means and complement failure bounds -/

namespace HadwigerConstant.SmallGraphs
open Graph Probability Arithmetic.SmallGraphConcentration Arithmetic.SmallGraphStageParameters
open Arithmetic.SmallGraphLocalRates Arithmetic.SmallGraphPrivateRates
open scoped Classical
noncomputable section
universe u
variable {V : Type u} [Fintype V] [DecidableEq V]

/-- The actual per-vertex union probability, rather than a supplied rate. -/
theorem stage_union_presence_lt (p : PMF (Finset V)) {t : ℝ}
    (ht : 0 < t) (hu : 740 ≤ Real.log t) (j : ℕ)
    (hr : t / (10000 * Real.log t) ≤ stageR j t)
    (E : Fin (stageN j t) → Finset V)
    (hmarginal : ∀ v, (p.toOuterMeasure {I | v ∈ I}).toReal =
      1 / ((1 + 1 / (1000000 : ℝ)) * stageR j t))
    (hcover : ∀ v, (stageN j t : ℝ) / 1000000 ≤ eligibleCount E v) (v : V) :
    ((productPMF (fun _ : Fin (stageQ j) => survivingCopyLaw p E)).toOuterMeasure
      {W | v ∈ Finset.univ.biUnion W}).toReal < 1 - stageEta j - deviation := by
  rw [iid_union_presence]
  have hs := stage_complement_survival ht j
    (eventProbability_nonneg (survivingCopyLaw p E) {S | v ∈ S})
    (stage_survival_bound p ht hu j hr E hmarginal hcover v)
  linarith

/-- The union-size mean for every fixed test set used by sg:complement. -/
theorem stage_union_mean_le (p : PMF (Finset V)) {t : ℝ}
    (ht : 0 < t) (hu : 740 ≤ Real.log t) (j : ℕ)
    (hr : t / (10000 * Real.log t) ≤ stageR j t)
    (E : Fin (stageN j t) → Finset V)
    (hmarginal : ∀ v, (p.toOuterMeasure {I | v ∈ I}).toReal =
      1 / ((1 + 1 / (1000000 : ℝ)) * stageR j t))
    (hcover : ∀ v, (stageN j t : ℝ) / 1000000 ≤ eligibleCount E v) (X : Finset V) :
    expect (productPMF (fun _ : Fin (stageQ j) => survivingCopyLaw p E))
      (fun W => ((X ∩ Finset.univ.biUnion W).card : ℝ)) ≤
      (X.card : ℝ) * (1 - stageEta j - deviation) := by
  apply expect_card_inter_iid_union_le
  intro v _
  have h := stage_union_presence_lt p ht hu j hr E hmarginal hcover v
  rw [iid_union_presence] at h
  exact h.le

/-- The actual concentration theorem controls any fixed neighbour or
matching-end test once its deterministic threshold gap is checked. -/
theorem union_threshold_failure (G : SimpleGraph V) (p : PMF (Finset V))
    {t n : ℝ} (ht : 0 < t) (hu : 740 ≤ Real.log t) (hn1 : 1 ≤ n)
    (hn : n ≤ t ^ (6 / 5 : ℝ)) (j : ℕ)
    (hr : t / (10000 * Real.log t) ≤ stageR j t)
    (hp : ∀ I ∈ p.support, I.card ≤ stageSigma j t n)
    (E : Fin (stageN j t) → Finset V)
    (hmarginal : ∀ v, (p.toOuterMeasure {I | v ∈ I}).toReal =
      1 / ((1 + 1 / (1000000 : ℝ)) * stageR j t))
    (hcover : ∀ v, (stageN j t : ℝ) / 1000000 ≤ eligibleCount E v)
    (X : Finset V) (a : ℝ)
    (hgap : (X.card : ℝ) * (1 - stageEta j - deviation) + deviation * stageR j t ≤ a) :
    ((productPMF (fun _ : Fin (stageQ j) => survivingCopyLaw p E)).toOuterMeasure
      {W | a ≤ ((X ∩ Finset.univ.biUnion W).card : ℝ)}).toReal ≤
      2 * Real.exp (-t ^ (1 / 3 : ℝ)) := by
  let P := productPMF (fun _ : Fin (stageQ j) => survivingCopyLaw p E)
  let F := fun W : Fin (stageQ j) → Finset V => ((X ∩ Finset.univ.biUnion W).card : ℝ)
  have hmean := stage_union_mean_le p ht hu j hr E hmarginal hcover X
  have htau := basic_concentration_copies G p ht hu hn1 hn j (stageQ j) le_rfl hr le_rfl hp E X
    BasicObservable.unionSize
  have hsub : (P.toOuterMeasure {W | a ≤ F W}).toReal ≤
      (P.toOuterMeasure {W | deviation * stageR j t ≤ |F W - expect P F|}).toReal := by
    rw [← expect_indicator, ← expect_indicator]
    apply expect_mono
    intro W
    by_cases h : a ≤ F W
    · have htail : deviation * stageR j t ≤ |F W - expect P F| := by
        have habs := le_abs_self (F W - expect P F)
        change expect P F ≤ _ at hmean
        linarith
      simp only [Set.mem_setOf_eq, h, htail, if_true]
      exact le_rfl
    · simp only [Set.mem_setOf_eq, h, if_false]
      positivity
  exact hsub.trans htau

end
end HadwigerConstant.SmallGraphs
