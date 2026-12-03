import HadwigerConstant.Knitting.EligibleNeighborPruning

/-!
# Retaining the eligible-edge graph in the LRY vertex exchange

The final common-neighbour exchange needs the added vertex's tree edges
to end at selected eligible neighbours. This version keeps the actual
restricted graph instead of forgetting its edge information after
pruning. Forest minimality subsequently identifies its support with the
support of a minimal terminal tree in the original graph.
-/

set_option autoImplicit false
namespace HadwigerConstant.Knitting.LRY

open scoped Classical
universe u
variable {V : Type u} [Fintype V] {G : SimpleGraph V}

theorem exists_restricted_pruned_tree (A R N : Finset V) (u : V)
    (hR : R.Nonempty) (hRA : R ⊆ A) (hu : u ∉ A)
    (hA : (G.induce (A : Set V)).Connected)
    (hN : N ⊆ G.neighborFinset u) (hactive : (N ∩ A).Nonempty) :
    ∃ T : TerminalTree (eligibleGraph G u N) R, T.vertices ⊆ insert u A ∧
      T.vertices.card + (N ∩ A).card ≤ A.card + 1 + R.card ∧
      (N ∩ T.vertices).card ≤ R.card := by
  let G' := eligibleGraph G u N
  have hA' : (G'.induce (A : Set V)).Connected := by
    rw [eligibleGraph_induce A N u hu]
    exact hA
  have hact : ∃ z ∈ A, G'.Adj u z := by
    obtain ⟨z, hz⟩ := hactive
    obtain ⟨hzN, hzA⟩ := Finset.mem_inter.mp hz
    refine ⟨z, hzA, ?_⟩
    apply (G'.mem_neighborFinset u z).mp
    change z ∈ (eligibleGraph G u N).neighborFinset u
    rwa [eligibleGraph_neighbors N u hN]
  let paths : ∀ r : R, FirstNeighborPath G' A u r.val := fun r =>
    (exists_firstNeighborPath A u r.val (hRA r.property) hA' hact).some
  obtain ⟨T, hT⟩ := exists_terminalTree R (prunedStar paths) hR
    (prunedStar_contains paths) (prunedStar_connected paths)
  refine ⟨T, hT.trans (prunedStar_subset paths), ?_, ?_⟩
  · have hc := prunedStar_card_bound paths hu
    have hsize := Finset.card_le_card hT
    change (prunedStar paths).card + ((eligibleGraph G u N).neighborFinset u ∩ A).card ≤
      A.card + 1 + R.card at hc
    rw [eligibleGraph_neighbors N u hN] at hc
    omega
  · have hselected : N ∩ T.vertices ⊆ selectedNeighbors paths := by
      intro v hv
      obtain ⟨hvN, hvT⟩ := Finset.mem_inter.mp hv
      apply prunedStar_only_selected paths v (hT hvT)
      apply (G'.mem_neighborFinset u v).mp
      change v ∈ (eligibleGraph G u N).neighborFinset u
      rwa [eligibleGraph_neighbors N u hN]
    exact (Finset.card_le_card hselected).trans (selectedNeighbors_card paths)

end HadwigerConstant.Knitting.LRY
