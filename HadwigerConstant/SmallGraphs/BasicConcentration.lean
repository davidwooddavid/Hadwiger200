import HadwigerConstant.Graph.SamplingSurvivors
import HadwigerConstant.Probability.Support
import HadwigerConstant.Probability.ProductMaps
import HadwigerConstant.Probability.FiniteIndexAzuma

/-!
# Actual graph-sampling laws and the three basic concentration bounds

This is the graph-to-probability step in paper `sg:concentration`. All individual
samples are drawn independently from the actual support-valued law of
`sg:sampling`. Mapping to the original independent-set values recovers the
entire original joint product law. The checked deterministic survivor changes
then supply every bounded-differences hypothesis. The final stage-parameter
comparison with `exp(-t^(1/3))` is a separate arithmetic obligation.
-/

namespace HadwigerConstant.SmallGraphs

open Graph Probability
open scoped BigOperators Classical symmDiff

noncomputable section

universe u

variable {V : Type u} [Fintype V] [DecidableEq V]

/-- All actual possible samples, indexed by copy and sample number, in `sg:concentration`. -/
abbrev Samples (p : PMF (Finset V)) (q N : ℕ) := (Fin q × Fin N) → p.support

/-- The actual joint independent law in the graph experiment of `sg:concentration`. -/
def sampleLaw (p : PMF (Finset V)) (q N : ℕ) : PMF (Samples p q N) :=
  productPMF (fun _ => onSupport p)

/-- The sampled independent sets as original vertex sets in `sg:concentration`. -/
def sampledSets {p : PMF (Finset V)} {q N : ℕ} (a : Samples p q N) :
    Fin q × Fin N → Finset V := fun i => (a i).val

omit [DecidableEq V] in
/-- Support-valued sampling is exactly the full original independent-set
product law in paper `sg:concentration`. -/
theorem sampleLaw_map_sets (p : PMF (Finset V)) (q N : ℕ) :
    (sampleLaw p q N).map sampledSets = productPMF (fun _ : Fin q × Fin N => p) := by
  rw [sampleLaw]
  change (productPMF (fun _ : Fin q × Fin N => onSupport p)).map
    (fun a i => Subtype.val (a i)) = _
  rw [productPMF_map_coordinates]
  congr 1
  funext i
  exact onSupport_map_val p

/-- The fixed-copy restricted vertex set in paper `sg:concentration`. -/
def copyVertices {p : PMF (Finset V)} {q N : ℕ} (E : Fin N → Finset V)
    (P : Finset V) (i : Fin q) (a : Samples p q N) : Finset V :=
  P ∩ copiedSurvivors E (sampledSets a) i

/-- The restricted union of copies in paper `sg:concentration`. -/
def unionVertices {p : PMF (Finset V)} {q N : ℕ} (E : Fin N → Finset V)
    (P : Finset V) (a : Samples p q N) : Finset V :=
  P ∩ unionCopiedSurvivors E (sampledSets a)

/-- Literal bounded vertex changes for the graph observables in `sg:concentration`. -/
def BoundedSampleChanges {p : PMF (Finset V)} {q N : ℕ}
    (X : Samples p q N → Finset V) (σ : ℕ) : Prop :=
  ∀ s a a', (∀ k, k ≠ s → a k = a' k) → ((X a) ∆ (X a')).card ≤ 2 * σ

/-- Every possible sample change has the claimed support bound in a fixed
copy of the experiment in paper `sg:concentration`. -/
theorem copyVertices_bounded {p : PMF (Finset V)} {q N : ℕ} (E : Fin N → Finset V)
    (P : Finset V) (i : Fin q) (σ : ℕ)
    (hp : ∀ I ∈ p.support, I.card ≤ σ) :
    BoundedSampleChanges (copyVertices (p := p) E P i) σ := by
  intro s a a' hag
  exact copiedSurvivors_inter_symmDiff_card_le E (sampledSets a) (sampledSets a') s
    (fun k hk => congrArg Subtype.val (hag k hk)) σ
    (hp _ (a s).property) (hp _ (a' s).property) P i

/-- Every possible sample change has the claimed support bound for the union
of copies in paper `sg:concentration`. -/
theorem unionVertices_bounded {p : PMF (Finset V)} {q N : ℕ} (E : Fin N → Finset V)
    (P : Finset V) (σ : ℕ) (hp : ∀ I ∈ p.support, I.card ≤ σ) :
    BoundedSampleChanges (unionVertices (p := p) (q := q) E P) σ := by
  intro s a a' hag
  exact unionCopiedSurvivors_inter_symmDiff_card_le E (sampledSets a) (sampledSets a') s
    (fun k hk => congrArg Subtype.val (hag k hk)) σ
    (hp _ (a s).property) (hp _ (a' s).property) P

omit [Fintype V] in
/-- Vertex cardinality has sensitivity `2σ` under the actual graph samples
in paper `sg:concentration`. -/
theorem size_boundedDifferences {p : PMF (Finset V)} {q N : ℕ}
    (X : Samples p q N → Finset V) (σ : ℕ) (hX : BoundedSampleChanges X σ) :
    BoundedDifferences (fun a => ((X a).card : ℝ)) (fun _ => 2 * (σ : ℝ)) := by
  intro s a a' hag
  have hsize : (((X a) ∆ (X a')).card : ℝ) ≤ 2 * (σ : ℝ) := by exact_mod_cast hX s a a' hag
  exact (abs_card_sub_le_of_symmDiff_subset (X a) (X a') ((X a) ∆ (X a'))
    (Finset.Subset.refl _)).trans hsize

omit [Fintype V] in
/-- Fractional chromatic number has sensitivity `2σ` under the actual graph
samples in paper `sg:concentration`. -/
theorem fractional_boundedDifferences (G : SimpleGraph V) {p : PMF (Finset V)} {q N : ℕ}
    (X : Samples p q N → Finset V) (σ : ℕ) (hX : BoundedSampleChanges X σ) :
    BoundedDifferences (fun a => fractionalChromaticNumber (G.induce ((X a : Finset V) : Set V)))
      (fun _ => 2 * (σ : ℝ)) := by
  intro s a a' hag
  have hsize : (((X a) ∆ (X a')).card : ℝ) ≤ 2 * (σ : ℝ) := by exact_mod_cast hX s a a' hag
  exact (abs_fractionalChromaticNumber_induce_sub_le_symmDiff (G := G) (X a) (X a')).trans hsize

/-- Exact squared sensitivity budget for the individual samples in `sg:concentration`. -/
theorem sample_squared_budget (q N σ : ℕ) :
    2 * (∑ _ : Fin q × Fin N, (2 * (σ : ℝ)) ^ 2) =
      8 * (q : ℝ) * (N : ℝ) * (σ : ℝ) ^ 2 := by
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
    nsmul_eq_mul, Nat.cast_mul]
  ring

/-- The actual cardinality-observable concentration estimate underlying
paper `sg:concentration`, before the final stage-numerical comparison. -/
theorem size_concentration {p : PMF (Finset V)} {q N : ℕ}
    (X : Samples p q N → Finset V) (σ : ℕ) (hX : BoundedSampleChanges X σ)
    (s : ℝ) (hs : 0 ≤ s) :
    ((sampleLaw p q N).toOuterMeasure
      {a | s ≤ |((X a).card : ℝ) - expect (sampleLaw p q N) (fun a => ((X a).card : ℝ))|}).toReal ≤
      2 * Real.exp (-s ^ 2 / (8 * (q : ℝ) * (N : ℝ) * (σ : ℝ) ^ 2)) := by
  have h := bounded_differences_pmf_fintype (fun _ : Fin q × Fin N => onSupport p)
    (fun a => ((X a).card : ℝ)) (fun _ => 2 * (σ : ℝ)) (fun _ => by positivity)
    (size_boundedDifferences X σ hX) s hs
  rw [sample_squared_budget] at h
  exact h

/-- The actual fractional-chromatic concentration estimate underlying
paper `sg:concentration`, before the final stage-numerical comparison. -/
theorem fractional_concentration (G : SimpleGraph V) {p : PMF (Finset V)} {q N : ℕ}
    (X : Samples p q N → Finset V) (σ : ℕ) (hX : BoundedSampleChanges X σ)
    (s : ℝ) (hs : 0 ≤ s) :
    ((sampleLaw p q N).toOuterMeasure
      {a | s ≤ |fractionalChromaticNumber (G.induce ((X a : Finset V) : Set V)) -
        expect (sampleLaw p q N) (fun a => fractionalChromaticNumber
          (G.induce ((X a : Finset V) : Set V)))|}).toReal ≤
      2 * Real.exp (-s ^ 2 / (8 * (q : ℝ) * (N : ℝ) * (σ : ℝ) ^ 2)) := by
  have h := bounded_differences_pmf_fintype (fun _ : Fin q × Fin N => onSupport p)
    (fun a => fractionalChromaticNumber (G.induce ((X a : Finset V) : Set V)))
    (fun _ => 2 * (σ : ℝ)) (fun _ => by positivity)
    (fractional_boundedDifferences G X σ hX) s hs
  rw [sample_squared_budget] at h
  exact h

end

end HadwigerConstant.SmallGraphs
