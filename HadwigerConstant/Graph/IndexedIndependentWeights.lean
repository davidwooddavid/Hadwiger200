import HadwigerConstant.Graph.FractionalColoring

/-!
# Weights on an indexed family of independent sets

Paper `sg:localisation` projects all colour classes of a clique-blow-up colouring.
Different classes can have the same projection. The construction below adds
their weights and proves the total and vertex-marginal identities by finite
double counting.
-/

namespace HadwigerConstant.Graph.IndependentSetWeights

open scoped BigOperators Classical

noncomputable section

universe u v

variable {V : Type u} {ι : Type v} [Fintype ι] {G : SimpleGraph V}

/-- Indexed independent-set weights, with coincident projections added, in `sg:localisation`. -/
def ofIndexed (S : ι → Finset V) (hS : ∀ i, G.IsIndepSet (S i : Set V))
    (a : ι → ℝ) (ha : ∀ i, 0 ≤ a i) : IndependentSetWeights G where
  weight J := ∑ i, if S i = J then a i else 0
  nonneg J := Finset.sum_nonneg (fun i _ => by
    split_ifs
    · exact ha i
    · exact le_rfl)
  off_independent J hJ := by
    apply Finset.sum_eq_zero
    intro i _
    by_cases h : S i = J
    · exact False.elim (hJ (h ▸ hS i))
    · simp [h]

variable [Fintype V]

/-- Finite change of summation for the projected colour classes in `sg:localisation`. -/
theorem sum_test_ofIndexed (S : ι → Finset V) (hS : ∀ i, G.IsIndepSet (S i : Set V))
    (a : ι → ℝ) (ha : ∀ i, 0 ≤ a i) (test : Finset V → ℝ) :
    (∑ J, test J * (ofIndexed S hS a ha).weight J) = ∑ i, test (S i) * a i := by
  simp only [ofIndexed, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  calc
    (∑ J, test J * (if S i = J then a i else 0)) =
        ∑ J, if S i = J then test (S i) * a i else 0 := by
      apply Finset.sum_congr rfl
      intro J _
      by_cases h : S i = J <;> simp [h]
    _ = _ := by simp

/-- Projection and merging preserve the total colour-class weight in `sg:localisation`. -/
theorem total_ofIndexed (S : ι → Finset V) (hS : ∀ i, G.IsIndepSet (S i : Set V))
    (a : ι → ℝ) (ha : ∀ i, 0 ≤ a i) : (ofIndexed S hS a ha).total = ∑ i, a i := by
  simpa only [total, one_mul] using sum_test_ofIndexed S hS a ha (fun _ => 1)

/-- Exact projected colour-class membership weight in paper `sg:localisation`. -/
theorem marginal_ofIndexed (S : ι → Finset V) (hS : ∀ i, G.IsIndepSet (S i : Set V))
    (a : ι → ℝ) (ha : ∀ i, 0 ≤ a i) (x : V) :
    (ofIndexed S hS a ha).marginal x = ∑ i, if x ∈ S i then a i else 0 := by
  simpa only [marginal, ite_mul, one_mul, zero_mul] using
    sum_test_ofIndexed S hS a ha (fun J => if x ∈ J then 1 else 0)

end

end HadwigerConstant.Graph.IndependentSetWeights
