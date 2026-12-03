import HadwigerConstant.Graph.FractionalColoring
import Mathlib.Topology.Instances.RealVectorSpace
import Mathlib.Topology.Order.Compact

/-!
# Dual fractional-colouring weights

This file proves the elementary weak-duality direction for the dual weights
in equation `pre:fractionaldual`. The reverse inequality, which requires
linear-programming duality, remains a separate obligation.
-/

set_option autoImplicit false

namespace HadwigerConstant.Graph

open scoped Classical
universe u
variable {V : Type u} [Fintype V] {G : SimpleGraph V}

/-- Vertex weights feasible for the dual displayed in `pre:fractionaldual`. -/
structure FractionalDualWeights (G : SimpleGraph V) where
  weight : V → ℝ
  nonneg : ∀ v, 0 ≤ weight v
  independent_sum_le : ∀ I : Finset V, G.IsIndepSet (I : Set V) → ∑ v ∈ I, weight v ≤ 1

namespace FractionalDualWeights

def total (d : FractionalDualWeights G) : ℝ := ∑ v, d.weight v

omit [Fintype V] in
lemma weight_le_one (d : FractionalDualWeights G) (v : V) : d.weight v ≤ 1 := by
  simpa using d.independent_sum_le {v} (by simp [SimpleGraph.IsIndepSet])

lemma total_nonneg (d : FractionalDualWeights G) : 0 ≤ d.total :=
  Finset.sum_nonneg fun v _ => d.nonneg v

lemma total_le_card (d : FractionalDualWeights G) : d.total ≤ Fintype.card V := by
  simpa [total] using Finset.sum_le_sum (s := Finset.univ) (fun v _ => d.weight_le_one v)

/-- The finite double counting behind weak fractional-colouring duality. -/
lemma weighted_marginal_identity (d : FractionalDualWeights G) (c : FractionalColoring G) :
    (∑ v, d.weight v * c.weights.marginal v) =
      ∑ I : Finset V, c.weights.weight I * ∑ v ∈ I, d.weight v := by
  simp only [IndependentSetWeights.marginal, Finset.mul_sum, mul_ite, mul_zero]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro I _
  simp [mul_comm]

/-- The weak-duality inequality in equation `pre:fractionaldual`.
It is proved for every feasible primal/dual pair, without assuming equality of optima. -/
theorem weak_duality (d : FractionalDualWeights G) (c : FractionalColoring G) :
    d.total ≤ c.total := by
  calc
    d.total = ∑ v, d.weight v * 1 := by simp [total]
    _ ≤ ∑ v, d.weight v * c.weights.marginal v := by
      apply Finset.sum_le_sum
      intro v _
      exact mul_le_mul_of_nonneg_left (c.cover v) (d.nonneg v)
    _ = ∑ I : Finset V, c.weights.weight I * ∑ v ∈ I, d.weight v :=
      d.weighted_marginal_identity c
    _ ≤ ∑ I : Finset V, c.weights.weight I := by
      apply Finset.sum_le_sum
      intro I _
      by_cases hI : G.IsIndepSet (I : Set V)
      · simpa using mul_le_mul_of_nonneg_left (d.independent_sum_le I hI) (c.weights.nonneg I)
      · simp [c.weights.off_independent I hI]
    _ = c.total := rfl

end FractionalDualWeights

/-- The feasible vertex vectors in the displayed dual programme. -/
def FractionalDualFeasible (G : SimpleGraph V) (w : V → ℝ) : Prop :=
  (∀ v, 0 ≤ w v) ∧ ∀ I : Finset V, G.IsIndepSet (I : Set V) → ∑ v ∈ I, w v ≤ 1

omit [Fintype V] in
/-- Dual feasibility is a closed set, since every condition is a continuous linear inequality. -/
lemma fractionalDualFeasible_isClosed (G : SimpleGraph V) :
    IsClosed {w : V → ℝ | FractionalDualFeasible G w} := by
  unfold FractionalDualFeasible
  simp only [Set.setOf_and, Set.setOf_forall]
  apply IsClosed.inter
  · exact isClosed_iInter fun v => isClosed_le continuous_const (continuous_apply v)
  · apply isClosed_iInter
    intro I
    apply isClosed_iInter
    intro _hI
    exact isClosed_le (continuous_finsetSum I (fun v _ => continuous_apply v))
      (continuous_const : Continuous (fun _ : V → ℝ => (1 : ℝ)))

omit [Fintype V] in
/-- Singleton independent sets bound every dual coordinate between zero and one. -/
lemma fractionalDualFeasible_subset_box (G : SimpleGraph V) :
    {w : V → ℝ | FractionalDualFeasible G w} ⊆ Set.Icc (fun _ => 0) (fun _ => 1) := by
  intro w hw
  refine ⟨hw.1, ?_⟩
  intro v
  simpa using hw.2 {v} (by simp [SimpleGraph.IsIndepSet])

omit [Fintype V] in
/-- The dual feasible set is compact in the finite-dimensional real vector space. -/
lemma fractionalDualFeasible_isCompact (G : SimpleGraph V) :
    IsCompact {w : V → ℝ | FractionalDualFeasible G w} :=
  isCompact_Icc.of_isClosed_subset (fractionalDualFeasible_isClosed G)
    (fractionalDualFeasible_subset_box G)

/-- The dual maximum in `pre:fractionaldual` is attained.
Equality of this maximum with the primal minimum still requires strong duality. -/
theorem exists_maximal_fractionalDualWeights (G : SimpleGraph V) :
    ∃ d : FractionalDualWeights G, ∀ e : FractionalDualWeights G, e.total ≤ d.total := by
  have hzero : FractionalDualFeasible G (fun _ => 0) := by
    constructor
    · intro v; exact le_rfl
    · intro I _; simp
  have hnon : {w : V → ℝ | FractionalDualFeasible G w}.Nonempty := ⟨_, hzero⟩
  have hc : Continuous (fun w : V → ℝ => ∑ v, w v) :=
    continuous_finsetSum Finset.univ (fun v _ => continuous_apply v)
  obtain ⟨w, hw, hmax⟩ := (fractionalDualFeasible_isCompact G).exists_isMaxOn hnon hc.continuousOn
  refine ⟨⟨w, hw.1, hw.2⟩, ?_⟩
  intro e
  exact hmax ⟨e.nonneg, e.independent_sum_le⟩

end HadwigerConstant.Graph
