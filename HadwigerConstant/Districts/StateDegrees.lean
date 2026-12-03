import HadwigerConstant.Districts.ContractionProcess
import HadwigerConstant.Graph.ClosedNeighbourhood

/-!
# Exact original and contracted neighbourhood counts in a process state

A surviving original vertex's current neighbourhood splits into its
unchanged original neighbours and its contracted-block neighbours.
The actual neighbour-set equivalence gives the exact degree identity,
which converts the two deletion stopping conditions into a lower bound
on the degree in the graph induced by surviving originals.
-/

set_option autoImplicit false
namespace HadwigerConstant.Districts.Weighted

open Graph
open scoped Classical
universe u
variable {V : Type u} {G : SimpleGraph V}

namespace State
variable (S : State G)

noncomputable def neighborsEquiv (v : S.originals) : S.graph.neighborSet (Sum.inr v) ≃
    (G.induce (S.originals : Set V)).neighborSet v ⊕ (contractedNeighbors S v) where
  toFun x := by
    rcases x with ⟨x, hx⟩
    cases x with
    | inl A => exact Sum.inr ⟨A, by simp only [contractedNeighbors, Finset.mem_filter, Finset.mem_univ, true_and]; exact hx⟩
    | inr w => exact Sum.inl ⟨w, (S.original_adj v w).mp hx⟩
  invFun x := by
    cases x with
    | inl w => exact ⟨Sum.inr w.val, (S.original_adj v w.val).mpr w.property⟩
    | inr A => exact ⟨Sum.inl A.val, (Finset.mem_filter.mp A.property).2⟩
  left_inv x := by rcases x with ⟨x, hx⟩; cases x <;> rfl
  right_inv x := by cases x <;> rfl

lemma degree_decomposition (v : S.originals) :
    S.graph.degree (Sum.inr v) = (G.induce (S.originals : Set V)).degree v + (contractedNeighbors S v).card := by
  have hc := Fintype.card_congr (S.neighborsEquiv v)
  simpa only [Fintype.card_sum, SimpleGraph.card_neighborSet_eq_degree, Fintype.card_coe] using hc

end State

/-- The actual induced original graph degree bound after rules i and ii stop. -/
theorem Terminal.original_induced_degree {a t Q : ℝ} {S : State G}
    (hS : Terminal a t Q S) (ha : 1 < a) (_ht : 0 ≤ t) (v : S.originals) :
    (a - 1) * t < ((G.induce (S.originals : Set V)).degree v : ℝ) := by
  have ha0 : 0 < a := by linarith
  have hdeg := hS.original_degree v
  have hN := hS.contracted_neighbors ha0 v
  have hsplit : (S.graph.degree (Sum.inr v) : ℝ) =
      (G.induce (S.originals : Set V)).degree v + (contractedNeighbors S v).card := by
    exact_mod_cast S.degree_decomposition v
  have hmul := (lt_div_iff₀ ha0).mp hN
  have hprod := mul_le_mul_of_nonneg_right hdeg (show 0 ≤ a - 1 by linarith)
  nlinarith

end HadwigerConstant.Districts.Weighted
