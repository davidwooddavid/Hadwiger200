import HadwigerConstant.Graph.ContractionCounts

/-!
# The common-neighbour count in Thomas--Wollan Lemma3.1

Both nonadjacent endpoints are absent from both neighbourhoods. The
common-neighbour set also omits these two named terminals. Keeping both
savings gives the exact n+3k-4 degree threshold for short linkages.
-/

set_option autoImplicit false
namespace HadwigerConstant.Linkage.ThomasWollan
open Graph
open scoped Classical
universe u
variable {V : Type u} [Fintype V] [DecidableEq V] {G : SimpleGraph V}

lemma common_outside_lower (X : Finset V) (s t : V) (hst : s ≠ t)
    (hs : s ∈ X) (ht : t ∈ X) (hnot : ¬ G.Adj s t) :
    G.degree s + G.degree t + 4 ≤
      Fintype.card V + X.card + ((commonNeighbours G s t) \ X).card := by
  let N := G.neighborFinset s
  let M := G.neighborFinset t
  have hnotrev : ¬ G.Adj t s := fun h => hnot h.symm
  have hne : s ∉ N ∪ M ∧ t ∉ N ∪ M := by
    simp [N, M, hnot, hnotrev]
  have hu : (N ∪ M).card + 2 ≤ Fintype.card V := by
    have hsub : insert s (insert t (N ∪ M)) ⊆ (Finset.univ : Finset V) := Finset.subset_univ _
    have hc := Finset.card_le_card hsub
    rw [Finset.card_univ, Finset.card_insert_of_notMem (by simp [hst, hne.1]),
      Finset.card_insert_of_notMem hne.2] at hc
    omega
  have hc : (commonNeighbours G s t).card + (N ∪ M).card = G.degree s + G.degree t := by
    simpa only [commonNeighbours, N, M, SimpleGraph.card_neighborFinset_eq_degree] using Finset.card_inter_add_card_union N M
  have hinside : ((commonNeighbours G s t) ∩ X).card + 2 ≤ X.card := by
    have hsub : insert s (insert t ((commonNeighbours G s t) ∩ X)) ⊆ X := by
      simp only [Finset.insert_subset_iff]
      exact ⟨hs, ht, Finset.inter_subset_right⟩
    have hsnot : s ∉ (commonNeighbours G s t) ∩ X := by simp
    have htnot : t ∉ (commonNeighbours G s t) ∩ X := by simp
    have h := Finset.card_le_card hsub
    rw [Finset.card_insert_of_notMem (by simp [hst, hsnot]), Finset.card_insert_of_notMem htnot] at h
    omega
  have hsplit := Finset.card_sdiff_add_card_inter (commonNeighbours G s t) X
  omega

/-- Every unresolved pair has enough actual nonterminal common neighbours
for the greedy distinct representative construction in source Lemma3.1. -/
lemma common_outside_many (k : ℕ) (X : Finset V) (hX : X.card ≤ 2 * k)
    (hdegree : Fintype.card V + 3 * k ≤ 2 * G.minDegree + 4)
    (s t : V) (hst : s ≠ t) (hs : s ∈ X) (ht : t ∈ X) (hnot : ¬ G.Adj s t) :
    k ≤ ((commonNeighbours G s t) \ X).card := by
  have hl := common_outside_lower X s t hst hs ht hnot
  have hds := G.minDegree_le_degree s
  have hdt := G.minDegree_le_degree t
  omega

end HadwigerConstant.Linkage.ThomasWollan
