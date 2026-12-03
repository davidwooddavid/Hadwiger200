import HadwigerConstant.Linkage.PartialNeighbours
import HadwigerConstant.Linkage.PartialAugment

/-! # The full exterior3k-2 neighbour bound in TW Claim4.2 -/

set_option autoImplicit false
namespace HadwigerConstant.Linkage.ThomasWollan.Partial
open Graph Paths
open scoped Classical
universe u
variable {V : Type u} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {k bound : ℕ}
variable {ends : Fin k → Bool → V} {L : Partial G ends bound}

lemma neighbor_count_eq_sum (L : Partial G ends bound) (v : V) :
    (G.neighborFinset v ∩ L.vertices).card = ∑ i, (G.neighborFinset v ∩ L.branch i).card := by
  have heq : G.neighborFinset v ∩ L.vertices =
      Finset.univ.biUnion (fun i => G.neighborFinset v ∩ L.branch i) := by
    ext x
    simp only [vertices, Finset.mem_inter, Finset.mem_biUnion, Finset.mem_univ, true_and]
    tauto
  rw [heq]
  apply Finset.card_biUnion
  intro i _ j _ hij
  exact (L.disjoint hij).mono Finset.inter_subset_right Finset.inter_subset_right

lemma IsMinimum.branch_neighbors_le_three (hL : L.IsMinimum) (hbound : 2 ≤ bound)
    (v : V) (hv : v ∉ L.vertices) (i : Fin k) : (G.neighborFinset v ∩ L.branch i).card ≤ 3 := by
  cases hp : L.route i with
  | none => exact (hL.unresolved_neighbors_le_one hbound i hp v hv).trans (by norm_num)
  | some p =>
    have heq : G.neighborFinset v ∩ L.branch i = p.neighborsOn v := by
      ext x
      rw [branch_some i p hp]
      simp only [Finset.mem_inter, SimpleGraph.mem_neighborFinset, List.mem_toFinset,
        GraphPath.neighborsOn, Finset.mem_filter]
      exact and_comm
    rw [heq]
    exact hL.neighborsOn_le_three i p hp v hv

/-- The complete last assertion of TW Claim4.2, including the exact saving
from an unresolved pair. The form with+2 avoids natural subtraction. -/
theorem IsMinimum.exterior_neighbor_bound (hL : L.IsMinimum) (hbound : 2 ≤ bound)
    (hbad : ¬ Nonempty (Graph.Linkage G ends)) (v : V) (hv : v ∉ L.vertices) :
    (G.neighborFinset v ∩ L.vertices).card + 2 ≤ 3 * k := by
  obtain ⟨i, hi⟩ := L.exists_unresolved hbad
  have hsum : (∑ j : Fin k, ((G.neighborFinset v ∩ L.branch j).card + if j = i then 2 else 0)) ≤
      ∑ _j : Fin k, 3 := by
    apply Finset.sum_le_sum
    intro j _
    by_cases hj : j = i
    · subst j
      have hb := hL.unresolved_neighbors_le_one hbound i hi v hv
      simp only [ite_true]
      omega
    · simpa only [if_neg hj, add_zero] using hL.branch_neighbors_le_three hbound v hv j
  rw [Finset.sum_add_distrib] at hsum
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_comm k 3] at hsum
  rw [← L.neighbor_count_eq_sum v] at hsum
  exact hsum

end HadwigerConstant.Linkage.ThomasWollan.Partial
