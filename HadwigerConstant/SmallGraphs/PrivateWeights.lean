import HadwigerConstant.Graph.FractionalDualRestriction
import HadwigerConstant.SmallGraphs.PrivateSets

/-!
# Dual weights chosen from the specified copy alone

The choice below depends only on G,H and the one fixed surviving copy.
The other copies and all allocation seeds are absent from its arguments.
Its exact total and its feasibility on every actual private set are proved.
-/

namespace HadwigerConstant.SmallGraphs
open Graph Probability
open scoped BigOperators Classical
noncomputable section
universe u
variable {V : Type u} [DecidableEq V]

/-- A genuine dual optimum chosen before other copies or seeds are exposed. -/
def privateCopyDual (G : SimpleGraph V) (H W : Finset V) :
    FractionalDualWeights (G.induce ((H ∩ W : Finset V) : Set V)) :=
  Classical.choose (exists_optimal_fractionalDualWeights (G.induce ((H ∩ W : Finset V) : Set V)))

theorem privateCopyDual_total (G : SimpleGraph V) (H W : Finset V) :
    (privateCopyDual G H W).total = fractionalChromaticNumber (G.induce ((H ∩ W : Finset V) : Set V)) :=
  Classical.choose_spec (exists_optimal_fractionalDualWeights (G.induce ((H ∩ W : Finset V) : Set V)))

/-- The exact ambient weighting used by the conditional allocation argument. -/
def privateCopyWeight (G : SimpleGraph V) (H W : Finset V) : V → ℝ :=
  (privateCopyDual G H W).extendZero

theorem privateCopyWeight_bounds (G : SimpleGraph V) (H W : Finset V) (v : V) :
    privateCopyWeight G H W v ∈ Set.Icc 0 1 :=
  (privateCopyDual G H W).extendZero_bounds v

theorem privateCopyWeight_off_host (G : SimpleGraph V) (H W : Finset V)
    (v : V) (hv : v ∉ H) : privateCopyWeight G H W v = 0 :=
  (privateCopyDual G H W).extendZero_off v (fun h => hv (Finset.mem_inter.mp h).1)

theorem privateCopyWeight_off_copy (G : SimpleGraph V) (H W : Finset V)
    (v : V) (hv : v ∉ W) : privateCopyWeight G H W v = 0 :=
  (privateCopyDual G H W).extendZero_off v (fun h => hv (Finset.mem_inter.mp h).2)

/-- The total of the actual ambient weights on the specified copy is
exactly its induced fractional chromatic number. -/
theorem privateCopyWeight_total (G : SimpleGraph V) (H W : Finset V) :
    (∑ v ∈ W, privateCopyWeight G H W v) =
      fractionalChromaticNumber (G.induce ((H ∩ W : Finset V) : Set V)) := by
  have h := (privateCopyDual G H W).extendZero_sum
  rw [privateCopyDual_total] at h
  have heq : (∑ v ∈ H ∩ W, privateCopyWeight G H W v) = ∑ v ∈ W, privateCopyWeight G H W v := by
    apply Finset.sum_subset Finset.inter_subset_right
    intro v hvW hvInt
    have hvH : v ∉ H := fun h => hvInt (Finset.mem_inter.mpr ⟨h, hvW⟩)
    exact privateCopyWeight_off_host G H W v hvH
  exact heq.symm.trans h

/-- Restriction of the chosen optimum is feasible on the actual private
set, so its retained total is bounded by that set's fractional number. -/
theorem privateSet_weight_le_fractionalChromaticNumber (G : SimpleGraph V)
    {q : ℕ} (H : Finset V) (W : Fin q → Finset V) (seeds : Seeds V q) (i : Fin q) :
    (∑ v ∈ privateSet H W seeds i, privateCopyWeight G H (W i) v) ≤
      fractionalChromaticNumber (G.induce ((privateSet H W seeds i : Finset V) : Set V)) :=
  (privateCopyDual G H (W i)).retained_sum_le_fractionalChromaticNumber _ (privateSet_subset H W seeds i)

/-- The exact allocation observable appearing in concentration also
lower-bounds the fractional chromatic number of the actual private set. -/
theorem allocationWeight_le_private_fractionalChromaticNumber [Fintype V] (G : SimpleGraph V)
    {q : ℕ} (H : Finset V) (W : Fin q → Finset V) (seeds : Seeds V q) (i : Fin q) :
    allocationWeight Finset.univ W i (privateCopyWeight G H (W i)) seeds ≤
      fractionalChromaticNumber (G.induce ((privateSet H W seeds i : Finset V) : Set V)) := by
  rw [← privateSet_weight_eq_allocationWeight H W seeds i (privateCopyWeight G H (W i))
    (privateCopyWeight_off_host G H (W i))]
  exact privateSet_weight_le_fractionalChromaticNumber G H W seeds i

end
end HadwigerConstant.SmallGraphs
