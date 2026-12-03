import HadwigerConstant.SmallGraphs.ComplementTests
import HadwigerConstant.SmallGraphs.CutTests
import HadwigerConstant.SmallGraphs.HostImages
import HadwigerConstant.Probability.EventMonotonicity
import HadwigerConstant.Arithmetic.SmallGraphPrivateOrder

/-! # Full actual-host complement lemma sg:complement -/

namespace HadwigerConstant.SmallGraphs
open Graph Probability Arithmetic.SmallGraphConcentration Arithmetic.SmallGraphStageParameters
open Arithmetic.SmallGraphLocalRates Arithmetic.SmallGraphPrivateRates
open scoped Classical
noncomputable section
universe u
variable {V : Type u} [Fintype V]

/-- Full sg:complement on the actual induced localisation host. The
neighbour sets and matching tests are constructed before sampling. -/
theorem complement_success_actual_stage (G : SimpleGraph V) (p : PMF (Finset V))
    {t n : ℝ} (ht : 0 < t) (hu : 740 ≤ Real.log t) (hn1 : 1 ≤ n)
    (hn : n ≤ t ^ (6 / 5 : ℝ)) (hcard : (Fintype.card V : ℝ) ≤ n) (j : ℕ)
    (hr : t / (10000 * Real.log t) ≤ stageR j t)
    (hp : ∀ I ∈ p.support, I.card ≤ stageSigma j t n)
    (E : Fin (stageN j t) → Finset V)
    (hmarginal : ∀ v, (p.toOuterMeasure {I | v ∈ I}).toReal =
      1 / ((1 + 1 / (1000000 : ℝ)) * stageR j t))
    (hcover : ∀ v, (stageN j t : ℝ) / 1000000 ≤ eligibleCount E v)
    (H : Finset V) (hH : VertexConnected (G.induce (H : Set V)) (stageK j t)) :
    1 - 2 * (n + 1) ^ (cutSampleCount n (stageK j t) + 2) * Real.exp (-t ^ (1 / 3 : ℝ)) ≤
      ((productPMF (fun _ : Fin (stageQ j) => survivingCopyLaw p E)).toOuterMeasure
        {W | (∀ v ∈ H, stageEta j * stageK j t ≤
            (((H \ Finset.univ.biUnion W).filter (G.Adj v)).card : ℝ)) ∧
          VertexConnected (G.induce ((H \ Finset.univ.biUnion W : Finset V) : Set V))
            (stageK j t / 5)}).toReal := by
  let F := G.induce (H : Set V)
  let k := stageK j t
  let Gamma := fun v : (H : Set V) => fixedNeighbours F hH v
  let Ends := fun r : CutTestIndex F k n => matchingEnds (cutTestMatching F hH n r)
  let GammaImage := fun v : (H : Set V) => flatSet H (Gamma v)
  let EndsImage := fun r : CutTestIndex F k n => flatSet H (Ends r)
  have hGamma (v : (H : Set V)) : (GammaImage v).card = k := by
    rw [flatSet_card]
    exact (fixedNeighbours_spec F hH v).1
  have hEnds (r : CutTestIndex F k n) : ((EndsImage r).card : ℝ) ≤ 2 * (k : ℝ) / 3 := by
    rw [flatSet_card]
    exact cutTestMatching_ends_le F hH n r
  have hGood := complement_tests_success_actual_stage G p ht hu hn1 hn j hr hp E hmarginal hcover
    GammaImage hGamma EndsImage hEnds
  have hHcard : (Fintype.card (H : Set V) : ℝ) ≤ n := by
    have hh : H.card ≤ Fintype.card V := Finset.card_le_univ H
    have hr' : (H.card : ℝ) ≤ n := (show (H.card : ℝ) ≤ Fintype.card V by exact_mod_cast hh).trans hcard
    rw [host_card H]
    exact hr'
  have hIndex := cutTestIndex_card_le F k hHcard
  have hX1 : 1 ≤ (n + 1) ^ (cutSampleCount n k + 1) := one_le_pow₀ (by linarith)
  have hCount : (Fintype.card (H : Set V) : ℝ) + Fintype.card (CutTestIndex F k n) ≤
      (n + 1) ^ (cutSampleCount n k + 2) := by
    rw [show cutSampleCount n k + 2 = (cutSampleCount n k + 1) + 1 by omega, pow_succ]
    nlinarith
  have hRate : 1 - 2 * (n + 1) ^ (cutSampleCount n k + 2) * Real.exp (-t ^ (1 / 3 : ℝ)) ≤
      1 - 2 * ((Fintype.card (H : Set V) : ℝ) + Fintype.card (CutTestIndex F k n)) *
        Real.exp (-t ^ (1 / 3 : ℝ)) := by
    have h := mul_le_mul_of_nonneg_right hCount (Real.exp_pos (-t ^ (1 / 3 : ℝ))).le
    linarith
  apply (hRate.trans hGood).trans
  apply event_probability_mono
  intro W hW
  let U := Finset.univ.biUnion W
  have hDegree (v : (H : Set V)) : stageEta j * k ≤
      ((outsideNeighbours F (hostRestriction H U) v).card : ℝ) := by
    apply surviving_neighbours_of_fixed_test (hostRestriction H U) (Gamma v) v k (stageEta j)
      (fixedNeighbours_spec F hH v).1 (fixedNeighbours_spec F hH v).2
    rw [← host_image_inter_card H U (Gamma v)]
    exact (hW.1 v).le
  have h88 (v : (H : Set V)) : (88 / 100 : ℝ) * k ≤
      ((outsideNeighbours F (hostRestriction H U) v).card : ℝ) :=
    (mul_le_mul_of_nonneg_right (stageEta_bounds j).1 (Nat.cast_nonneg k)).trans (hDegree v)
  have hTests (r : CutTestIndex F k n) :
      ((matchingEnds (cutTestMatching F hH n r) ∩ hostRestriction H U).card : ℝ) < (k : ℝ) / 10 := by
    rw [← host_image_inter_card H U (Ends r)]
    exact hW.2 r
  have hk55 : 55 ≤ k := by
    have hround := private_rounding ht hu j hr
    have hk := stageR_le_stageK ht j
    have hd : (0 : ℝ) ≤ stageD j := Nat.cast_nonneg _
    norm_num [deviation] at hround
    have hreal : (55 : ℝ) ≤ k := by dsimp [k]; nlinarith
    exact_mod_cast hreal
  have hc := cut_tests_robust hk55 hH hHcard (hostRestriction H U) h88 hTests
  constructor
  · intro v hv
    have h := hDegree ⟨v, hv⟩
    rw [← flatSet_card H (outsideNeighbours F (hostRestriction H U) ⟨v, hv⟩),
      host_outside_neighbours_image G H U ⟨v, hv⟩] at h
    exact h
  · exact host_complement_connected G H U (k / 5) hc

end
end HadwigerConstant.SmallGraphs
