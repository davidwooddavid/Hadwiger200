import HadwigerConstant.SmallGraphs.Concentration

/-!
# Single-copy form of small-graph concentration

The localisation proof uses just one surviving set W. These adapters remove
the redundant one-element copy index from the already checked native-product
concentration theorem, preserving its actual mean and actual event law.
-/

namespace HadwigerConstant.SmallGraphs

open Graph Probability Arithmetic.SmallGraphConcentration Arithmetic.SmallGraphStageParameters
open scoped Classical

noncomputable section

universe u

/-- The literal single-copy probability and centre follow from the native
one-coordinate product tail, by its exact coordinate push-forward law. -/
theorem single_copy_tail_of_product {α : Type u} [Fintype α]
    (p : PMF α) (F : α → ℝ) (s B : ℝ)
    (h : ((productPMF (fun _ : Fin 1 => p)).toOuterMeasure
      {a | s ≤ |F (a 0) - expect (productPMF (fun _ : Fin 1 => p)) (fun a => F (a 0))|}).toReal ≤ B) :
    (p.toOuterMeasure {a | s ≤ |F a - expect p F|}).toReal ≤ B := by
  have heval := productPMF_map_eval (fun _ : Fin 1 => p) (0 : Fin 1)
  rw [← heval, PMF.toOuterMeasure_map_apply, expect_map]
  exact h

variable {V : Type u} [Fintype V] [DecidableEq V]

/-- The cardinality concentration used for each fixed separator and small
leaf in paper `sg:localisation`. -/
theorem single_copy_size_concentration (G : SimpleGraph V) (p : PMF (Finset V))
    {t n δ' : ℝ} (ht : 0 < t) (hu : 740 ≤ Real.log t)
    (hn1 : 1 ≤ n) (hn : n ≤ t ^ (6 / 5 : ℝ)) (j : ℕ)
    (hr : t / (10000 * Real.log t) ≤ stageR j t) (hδ : deviation ≤ δ')
    (hp : ∀ I ∈ p.support, I.card ≤ stageSigma j t n)
    (E : Fin (stageN j t) → Finset V) (P : Finset V) :
    ((survivingCopyLaw p E).toOuterMeasure
      {W | δ' * stageR j t ≤ |((P ∩ W).card : ℝ) -
        expect (survivingCopyLaw p E) (fun W => ((P ∩ W).card : ℝ))|}).toReal ≤
      2 * Real.exp (-t ^ (1 / 3 : ℝ)) := by
  apply single_copy_tail_of_product
  exact basic_concentration_copies G p ht hu hn1 hn j 1 (one_le_stageQ j) hr hδ hp E P (.copySize 0)

/-- The fractional-chromatic concentration used for each fixed connected
leaf in paper `sg:localisation`. -/
theorem single_copy_fractional_concentration (G : SimpleGraph V) (p : PMF (Finset V))
    {t n δ' : ℝ} (ht : 0 < t) (hu : 740 ≤ Real.log t)
    (hn1 : 1 ≤ n) (hn : n ≤ t ^ (6 / 5 : ℝ)) (j : ℕ)
    (hr : t / (10000 * Real.log t) ≤ stageR j t) (hδ : deviation ≤ δ')
    (hp : ∀ I ∈ p.support, I.card ≤ stageSigma j t n)
    (E : Fin (stageN j t) → Finset V) (P : Finset V) :
    ((survivingCopyLaw p E).toOuterMeasure
      {W | δ' * stageR j t ≤ |fractionalChromaticNumber (G.induce ((P ∩ W : Finset V) : Set V)) -
        expect (survivingCopyLaw p E) (fun W =>
          fractionalChromaticNumber (G.induce ((P ∩ W : Finset V) : Set V)))|}).toReal ≤
      2 * Real.exp (-t ^ (1 / 3 : ℝ)) := by
  apply single_copy_tail_of_product
  exact basic_concentration_copies G p ht hu hn1 hn j 1 (one_le_stageQ j) hr hδ hp E P (.fractional 0)

end

end HadwigerConstant.SmallGraphs
