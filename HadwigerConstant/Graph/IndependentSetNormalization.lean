import HadwigerConstant.Graph.IndependentSetKernel

/-!
# Empty-set padding and normalization

The final step of paper Lemma `sg:sampling` adds the missing mass at the empty
independent set and divides every mass by the prescribed positive total.
This preserves the support-size bound and divides every vertex marginal by
exactly that total.
-/

namespace HadwigerConstant.Graph

open scoped BigOperators Classical

noncomputable section

universe u

variable {V : Type u} [Fintype V] {G : SimpleGraph V}

/-- Add an empty-set deficit and normalize, as in paper `sg:sampling`. -/
def IndependentSetWeights.normalizeWithEmpty (w : IndependentSetWeights G)
    (β : ℝ) (hβ : 0 < β) (htotal : w.total ≤ β) : IndependentSetDistribution G where
  weights := (w.add (IndependentSetWeights.single G ∅
    (by simp [SimpleGraph.IsIndepSet]) (β - w.total) (sub_nonneg.mpr htotal))).scale
      (1 / β) (div_nonneg zero_le_one hβ.le)
  normalized := by
    rw [IndependentSetWeights.total_scale, IndependentSetWeights.total_add,
      IndependentSetWeights.total_single]
    field_simp
    ring

/-- Empty-set padding contributes zero to every vertex marginal in `sg:sampling`. -/
theorem IndependentSetWeights.normalizeWithEmpty_marginal (w : IndependentSetWeights G)
    (β : ℝ) (hβ : 0 < β) (htotal : w.total ≤ β) (x : V) :
    (w.normalizeWithEmpty β hβ htotal).marginal x = w.marginal x / β := by
  simp only [IndependentSetWeights.normalizeWithEmpty, IndependentSetDistribution.marginal]
  rw [IndependentSetWeights.marginal_scale, IndependentSetWeights.marginal_add,
    IndependentSetWeights.marginal_single]
  simp [div_eq_mul_inv, mul_comm]

/-- Empty-set padding retains the support-size bound in paper `sg:sampling`. -/
theorem IndependentSetWeights.normalizeWithEmpty_off_large (w : IndependentSetWeights G)
    (β : ℝ) (hβ : 0 < β) (htotal : w.total ≤ β) (σ : ℕ)
    (hw : ∀ J : Finset V, σ < J.card → w.weight J = 0)
    (J : Finset V) (hJ : σ < J.card) :
    (w.normalizeWithEmpty β hβ htotal).weights.weight J = 0 := by
  have hne : J ≠ ∅ := by intro h; subst J; simp at hJ
  simp [IndependentSetWeights.normalizeWithEmpty, IndependentSetWeights.scale,
    IndependentSetWeights.add, IndependentSetWeights.single, hw J hJ, hne]

end

end HadwigerConstant.Graph
