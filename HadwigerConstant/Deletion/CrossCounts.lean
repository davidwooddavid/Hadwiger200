import HadwigerConstant.Deletion.Core
import HadwigerConstant.Graph.ClosedNeighbourhood
import HadwigerConstant.Graph.ManyNeighbours

/-!
# Exact edge counts for the core

Summing the current degrees over a core counts its internal edges twice
and its edges to X once. These are the actual edge counts used before
the incidence application in paper6.7.
-/

set_option autoImplicit false
namespace HadwigerConstant.Deletion
open Graph
open scoped Classical
universe u
variable {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V)

theorem crossEdges_comm (A B : Finset V) : crossEdges G A B = crossEdges G B A := by
  unfold crossEdges
  rw [G.between_comm]

theorem between_degree (A B : Finset V) (hAB : Disjoint A B) (v : V) (hv : v ∈ A) :
    (G.between (A : Set V) (B : Set V)).degree v = (B.filter (fun w => G.Adj v w)).card := by
  have hvB : v ∉ B := fun h => Finset.disjoint_left.mp hAB hv h
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  congr 1
  ext w
  simp [SimpleGraph.between_adj, hv, hvB, and_comm]

theorem crossEdges_eq_sum (A B : Finset V) (hAB : Disjoint A B) :
    crossEdges G A B = ∑ v ∈ A, (B.filter (fun w => G.Adj v w)).card := by
  have hdisj : Disjoint (A : Set V) (B : Set V) := by simpa using hAB
  have hs := SimpleGraph.isBipartiteWith_sum_degrees_eq_card_edges
    (G.between_isBipartiteWith hdisj)
  have he : (G.between (A : Set V) (B : Set V)).edgeFinset.card = crossEdges G A B := by
    simp only [crossEdges, edgeCount_eq_nat_card_edgeSet, SimpleGraph.edgeFinset,
      Set.toFinset_card, ← Nat.card_eq_fintype_card]
  rw [he] at hs
  rw [← hs]
  apply Finset.sum_congr rfl
  intro v hv
  exact between_degree G A B hAB v hv

theorem inside_twice_eq_sum (Q : Finset V) :
    2 * edgeCount (G.induce (Q : Set V)) =
      ∑ v ∈ Q, (Q.filter (fun w => G.Adj v w)).card := by
  have hs := sum_degrees_eq_twice_edgeCount (G.induce (Q : Set V))
  rw [← hs]
  have hd (v : Q) : (G.induce (Q : Set V)).degree v =
      (Q.filter (fun w => G.Adj v.val w)).card := by
    rw [degree_induce_finset, neighbour_intersection_eq_filter]
  simp only [degree_eq_nat_card_neighborSet] at hd ⊢
  simp_rw [hd]
  rw [Finset.univ_eq_attach]
  exact Finset.sum_attach Q (fun v => (Q.filter (fun w => G.Adj v w)).card)

theorem core_degree_sum (X Q : Finset V) (hXQ : Disjoint X Q) :
    (∑ v ∈ Q, ((X ∪ Q).filter (fun w => G.Adj v w)).card) =
      crossEdges G Q X + 2 * edgeCount (G.induce (Q : Set V)) := by
  rw [crossEdges_eq_sum G Q X hXQ.symm, inside_twice_eq_sum G Q, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro v _
  rw [Finset.filter_union, Finset.card_union_of_disjoint
    (hXQ.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _))]

theorem core_incidence (X Y Q : Finset V) (t dY lam : ℝ)
    (hXQ : Disjoint X Q) (hQ : IsCore G X Y (lam * t) Q)
    (ht : 0 ≤ t) (hthreshold : 2 * dY + 1 + 1 / 1000 ≤ lam)
    (hdensity : (edgeCount (G.induce (Q : Set V)) : ℝ) ≤ dY * t * Q.card) :
    (1 + 1 / 1000) * t * Q.card ≤ (crossEdges G X Q : ℝ) := by
  have hsum : lam * t * Q.card ≤
      ∑ v ∈ Q, (((X ∪ Q).filter (fun w => G.Adj v w)).card : ℝ) := by
    simpa only [Finset.sum_const, nsmul_eq_mul, mul_comm] using
      Finset.sum_le_sum (fun v hv => hQ.2 v hv)
  have hid : (∑ v ∈ Q, (((X ∪ Q).filter (fun w => G.Adj v w)).card : ℝ)) =
      (crossEdges G Q X : ℝ) + 2 * edgeCount (G.induce (Q : Set V)) := by
    exact_mod_cast core_degree_sum G X Q hXQ
  rw [hid, crossEdges_comm G Q X] at hsum
  have hscale := mul_le_mul_of_nonneg_right hthreshold
    (mul_nonneg ht (Nat.cast_nonneg Q.card))
  nlinarith

assert_no_sorry crossEdges_comm
assert_no_sorry between_degree
assert_no_sorry crossEdges_eq_sum
assert_no_sorry inside_twice_eq_sum
assert_no_sorry core_degree_sum
assert_no_sorry core_incidence
#print axioms core_incidence
end HadwigerConstant.Deletion
