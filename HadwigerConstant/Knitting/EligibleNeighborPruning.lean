import HadwigerConstant.Knitting.NeighborPruning

/-!
# Selected-neighbour pruning for an arbitrary eligible neighbourhood

Only edges incident with the outside vertex are restricted. Thus all
old tree edges are retained. Applying the actual shortest-path pruning
in this restricted graph omits unselected eligible neighbours, and
pruning the resulting support back in the original graph preserves the
same exact order inequality.
-/

set_option autoImplicit false

namespace HadwigerConstant.Knitting

open scoped Classical

universe u
variable {V : Type u} [Fintype V] {G : SimpleGraph V}

def eligibleGraph (G : SimpleGraph V) (u : V) (N : Finset V) : SimpleGraph V where
  Adj x y := G.Adj x y ∧ (x = u → y ∈ N) ∧ (y = u → x ∈ N)
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.2, h.2.1⟩⟩
  loopless := ⟨fun x h => G.loopless.irrefl x h.1⟩

omit [Fintype V] in
theorem eligibleGraph_le (u : V) (N : Finset V) : eligibleGraph G u N ≤ G := fun _ _ h => h.1

omit [Fintype V] in
theorem eligibleGraph_induce (A N : Finset V) (u : V) (hu : u ∉ A) :
    (eligibleGraph G u N).induce (A : Set V) = G.induce (A : Set V) := by
  ext x y
  have hx : x.val ≠ u := fun h => hu (h ▸ x.property)
  have hy : y.val ≠ u := fun h => hu (h ▸ y.property)
  simp [eligibleGraph, hx, hy]

theorem eligibleGraph_neighbors (N : Finset V) (u : V) (hN : N ⊆ G.neighborFinset u) :
    (eligibleGraph G u N).neighborFinset u = N := by
  ext v
  rw [SimpleGraph.mem_neighborFinset]
  constructor
  · intro h
    exact h.2.1 rfl
  · intro hv
    have hadj := (G.mem_neighborFinset u v).mp (hN hv)
    exact ⟨hadj, fun _ => hv, fun h => (hadj.ne h.symm).elim⟩

/-- The arbitrary eligible-neighbour interface used in the Liu--Rolek--Yu exchanges. -/
theorem exists_eligible_pruned_tree_with_neighbor_bound (A R N : Finset V) (u : V)
    (hR : R.Nonempty) (hRA : R ⊆ A) (hu : u ∉ A)
    (hA : (G.induce (A : Set V)).Connected)
    (hN : N ⊆ G.neighborFinset u) (hactive : (N ∩ A).Nonempty) :
    ∃ T : TerminalTree G R, T.vertices ⊆ insert u A ∧
      T.vertices.card + (N ∩ A).card ≤ A.card + 1 + R.card ∧
      (N ∩ T.vertices).card ≤ R.card := by
  let G' := eligibleGraph G u N
  have hA' : (G'.induce (A : Set V)).Connected := by
    rwa [eligibleGraph_induce A N u hu]
  have hact' : ∃ z ∈ A, G'.Adj u z := by
    obtain ⟨z, hz⟩ := hactive
    obtain ⟨hzN, hzA⟩ := Finset.mem_inter.mp hz
    refine ⟨z, hzA, ?_⟩
    apply (G'.mem_neighborFinset u z).mp
    change z ∈ (eligibleGraph G u N).neighborFinset u
    rw [eligibleGraph_neighbors N u hN]
    exact hzN
  let paths : ∀ r : R, FirstNeighborPath G' A u r.val := fun r =>
    (exists_firstNeighborPath A u r.val (hRA r.property) hA' hact').some
  obtain ⟨T', hstar⟩ := exists_terminalTree R (prunedStar paths) hR
    (prunedStar_contains paths) (prunedStar_connected paths)
  have hsub := hstar.trans (prunedStar_subset paths)
  have hcard' := prunedStar_card_bound paths hu
  have hsize := Finset.card_le_card hstar
  have hcard : T'.vertices.card + (G'.neighborFinset u ∩ A).card ≤ A.card + 1 + R.card := by omega
  have hselected : G'.neighborFinset u ∩ T'.vertices ⊆ selectedNeighbors paths := by
    intro v hv
    obtain ⟨hvN, hvT⟩ := Finset.mem_inter.mp hv
    exact prunedStar_only_selected paths v (hstar hvT) ((G'.mem_neighborFinset u v).mp hvN)
  have hneigh := (Finset.card_le_card hselected).trans (selectedNeighbors_card paths)
  have hconn : (G.induce (T'.vertices : Set V)).Connected :=
    T'.connected.mono (fun _ _ h => (eligibleGraph_le (G := G) u N) h)
  obtain ⟨T, hT⟩ := exists_terminalTree R T'.vertices hR T'.contains hconn
  refine ⟨T, hT.trans hsub, ?_, ?_⟩
  have hle := Finset.card_le_card hT
  · change T'.vertices.card + ((eligibleGraph G u N).neighborFinset u ∩ A).card ≤ A.card + 1 + R.card at hcard
    rw [eligibleGraph_neighbors N u hN] at hcard
    omega
  · have hle : (N ∩ T.vertices).card ≤ (N ∩ T'.vertices).card :=
      Finset.card_le_card (Finset.inter_subset_inter_left hT)
    change (((eligibleGraph G u N).neighborFinset u) ∩ T'.vertices).card ≤ R.card at hneigh
    rw [eligibleGraph_neighbors N u hN] at hneigh
    exact hle.trans hneigh

theorem exists_eligible_pruned_tree (A R N : Finset V) (u : V)
    (hR : R.Nonempty) (hRA : R ⊆ A) (hu : u ∉ A)
    (hA : (G.induce (A : Set V)).Connected)
    (hN : N ⊆ G.neighborFinset u) (hactive : (N ∩ A).Nonempty) :
    ∃ T : TerminalTree G R, T.vertices ⊆ insert u A ∧
      T.vertices.card + (N ∩ A).card ≤ A.card + 1 + R.card := by
  obtain ⟨T, hsub, hcard, _⟩ := exists_eligible_pruned_tree_with_neighbor_bound A R N u hR hRA hu hA hN hactive
  exact ⟨T, hsub, hcard⟩

assert_no_sorry exists_eligible_pruned_tree
assert_no_sorry exists_eligible_pruned_tree_with_neighbor_bound
#print axioms exists_eligible_pruned_tree

end HadwigerConstant.Knitting
