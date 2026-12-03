import HadwigerConstant.Graph.FractionalStrongDuality

/-!
# Restricting and extending actual dual fractional weights

Paper sg:private chooses a dual optimum on one fixed induced vertex set,
extends it by zero, and restricts it to the allocated private subset.
These constructions preserve the actual vertex weights and prove the
weak-duality bound for every retained subset.
-/

namespace HadwigerConstant.Graph

open scoped BigOperators Classical
noncomputable section
universe u
variable {V : Type u} [DecidableEq V] {G : SimpleGraph V} {A B : Finset V}

namespace FractionalDualWeights

/-- Literal restriction through the inclusion of two induced vertex sets. -/
def restrictInduced (d : FractionalDualWeights (G.induce (A : Set V)))
    (B : Finset V) (hBA : B ⊆ A) : FractionalDualWeights (G.induce (B : Set V)) where
  weight v := d.weight ⟨v.val, hBA v.property⟩
  nonneg v := d.nonneg _
  independent_sum_le I hI := by
    let f : (B : Set V) ↪ (A : Set V) :=
      ⟨fun v => ⟨v.val, hBA v.property⟩,
        fun v w h => Subtype.ext (congrArg (fun x : (A : Set V) => x.val) h)⟩
    have hImage : (G.induce (A : Set V)).IsIndepSet ((I.image f : Finset (A : Set V)) : Set (A : Set V)) := by
      intro v hv w hw hne hAdj
      obtain ⟨v', hv', rfl⟩ := Finset.mem_image.mp hv
      obtain ⟨w', hw', rfl⟩ := Finset.mem_image.mp hw
      exact hI hv' hw' (fun h => hne (congrArg f h)) hAdj
    have h := d.independent_sum_le (I.image f) hImage
    rw [Finset.sum_image (fun _ _ _ _ heq => f.injective heq)] at h
    exact h

/-- The actual zero extension from the fixed copy to the ambient graph. -/
def extendZero (d : FractionalDualWeights (G.induce (A : Set V))) (v : V) : ℝ :=
  if hv : v ∈ A then d.weight ⟨v, hv⟩ else 0

theorem extendZero_on (d : FractionalDualWeights (G.induce (A : Set V)))
    (v : V) (hv : v ∈ A) : d.extendZero v = d.weight ⟨v, hv⟩ := by
  simp only [extendZero, dif_pos hv]

theorem extendZero_off (d : FractionalDualWeights (G.induce (A : Set V)))
    (v : V) (hv : v ∉ A) : d.extendZero v = 0 := by simp only [extendZero, dif_neg hv]

/-- Singleton dual constraints bound every actual extended vertex weight. -/
theorem extendZero_bounds (d : FractionalDualWeights (G.induce (A : Set V))) (v : V) :
    d.extendZero v ∈ Set.Icc 0 1 := by
  by_cases hv : v ∈ A
  · rw [d.extendZero_on v hv]
    exact ⟨d.nonneg _, d.weight_le_one _⟩
  · rw [d.extendZero_off v hv]
    norm_num

/-- Zero extension preserves the exact total weight on the fixed copy. -/
theorem extendZero_sum (d : FractionalDualWeights (G.induce (A : Set V))) :
    (∑ v ∈ A, d.extendZero v) = d.total := by
  rw [← Finset.sum_coe_sort A d.extendZero]
  apply Finset.sum_congr rfl
  intro v _
  exact d.extendZero_on v.val v.property

/-- On any retained subset, the weight is exactly the total of the
literal restricted dual solution. -/
theorem restrictInduced_total (d : FractionalDualWeights (G.induce (A : Set V)))
    (B : Finset V) (hBA : B ⊆ A) :
    (d.restrictInduced B hBA).total = ∑ v ∈ B, d.extendZero v := by
  rw [← Finset.sum_coe_sort B d.extendZero]
  apply Finset.sum_congr rfl
  intro v _
  exact (d.extendZero_on v.val (hBA v.property)).symm

/-- The private set's actual retained weight lower-bounds its actual
fractional chromatic number, with no optimality assumption on that subset. -/
theorem retained_sum_le_fractionalChromaticNumber
    (d : FractionalDualWeights (G.induce (A : Set V))) (B : Finset V) (hBA : B ⊆ A) :
    (∑ v ∈ B, d.extendZero v) ≤ fractionalChromaticNumber (G.induce (B : Set V)) := by
  rw [← d.restrictInduced_total B hBA]
  exact (d.restrictInduced B hBA).total_le_fractionalChromaticNumber

end FractionalDualWeights

end
end HadwigerConstant.Graph
