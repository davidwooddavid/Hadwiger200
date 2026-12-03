import HadwigerConstant.SmallGraphs.Concentration
import HadwigerConstant.Probability.LowerTail
import HadwigerConstant.Probability.BernoulliProduct
import HadwigerConstant.Arithmetic.SmallGraphLocalRates

/-! # The first actual failure bound in the private-set lemma -/

namespace HadwigerConstant.SmallGraphs
open Graph Probability Arithmetic.SmallGraphConcentration Arithmetic.SmallGraphStageParameters
open Arithmetic.SmallGraphLocalRates
open scoped Classical
noncomputable section
universe u
variable {V : Type u} [Fintype V] [DecidableEq V]

/-- The localisation mean and the actual single-copy concentration tail
give the manuscript's probability of a non-typical specified copy. -/
theorem private_typical_failure (G : SimpleGraph V) (p : PMF (Finset V))
    {t n : ℝ} (ht : 0 < t) (hu : 740 ≤ Real.log t) (hn1 : 1 ≤ n)
    (hn : n ≤ t ^ (6 / 5 : ℝ)) (j : ℕ)
    (hr : t / (10000 * Real.log t) ≤ stageR j t)
    (hp : ∀ I ∈ p.support, I.card ≤ stageSigma j t n)
    (E : Fin (stageN j t) → Finset V) (H : Finset V)
    (hmean : stageXi j * stageR j t < expect (survivingCopyLaw p E) (fun W =>
      fractionalChromaticNumber (G.induce ((H ∩ W : Finset V) : Set V))))
    (i : Fin (stageQ j)) :
    ((productPMF (fun _ : Fin (stageQ j) => survivingCopyLaw p E)).toOuterMeasure
      {W | fractionalChromaticNumber (G.induce ((H ∩ W i : Finset V) : Set V)) ≤
        (stageXi j - deviation) * stageR j t}).toReal ≤ 2 * Real.exp (-t ^ (1 / 3 : ℝ)) := by
  let P := productPMF (fun _ : Fin (stageQ j) => survivingCopyLaw p E)
  let F := fun W : Fin (stageQ j) → Finset V =>
    fractionalChromaticNumber (G.induce ((H ∩ W i : Finset V) : Set V))
  have hMeanProduct : stageXi j * stageR j t ≤ expect P F := by
    rw [expect_productPMF_coordinate (fun _ : Fin (stageQ j) => survivingCopyLaw p E) i
      (fun W => fractionalChromaticNumber (G.induce ((H ∩ W : Finset V) : Set V)))]
    exact hmean.le
  have htail := basic_concentration_copies G p ht hu hn1 hn j (stageQ j) le_rfl hr le_rfl hp E H
    (BasicObservable.fractional i)
  have hbound := lower_tail_le_centered_tail P F (stageXi j * stageR j t) (deviation * stageR j t) hMeanProduct
  have hthreshold : (stageXi j - deviation) * stageR j t =
      stageXi j * stageR j t - deviation * stageR j t := by ring
  rw [hthreshold]
  exact hbound.trans htail

end
end HadwigerConstant.SmallGraphs
