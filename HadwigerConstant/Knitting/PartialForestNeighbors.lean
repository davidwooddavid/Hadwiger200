import HadwigerConstant.Knitting.PartialForestExchange
import HadwigerConstant.Knitting.NeighborPruning

/-!
# Active components and the first partial-forest degree exchange

The active components of owner j are exactly those meeting an external
vertex's neighbourhood. Their terminal paths construct the paper's
selected-neighbour replacement tree. No candidate or degree-reduction
hypothesis is assumed in the resulting exchange bound.
-/

set_option autoImplicit false

namespace HadwigerConstant.Knitting.PartialForest

open scoped Classical

universe u v
variable {V : Type u} [Fintype V] {I : Type v} {G : SimpleGraph V} {groups : I → Finset V}

noncomputable def activeComponents (F : PartialForest G groups) (j : I) (u : V) :
    Finset (ForestPiece G groups) :=
  (F.ownerComponents j).filter (fun B => (G.neighborFinset u ∩ B.tree.vertices).Nonempty)

theorem active_subset (F : PartialForest G groups) (j : I) (u : V) :
    F.activeComponents j u ⊆ F.components := by
  intro B hB
  exact (Finset.mem_filter.mp (Finset.mem_filter.mp hB).1).1

theorem active_owner (F : PartialForest G groups) (j : I) (u : V)
    (B : ForestPiece G groups) (hB : B ∈ F.activeComponents j u) : B.owner = j :=
  (Finset.mem_filter.mp (Finset.mem_filter.mp hB).1).2

theorem active_roots_subset (F : PartialForest G groups) (j : I) (u : V) :
    (F.activeComponents j u).biUnion (fun B => B.roots) ⊆ groups j := by
  intro r hr
  obtain ⟨B, hB, hrB⟩ := Finset.mem_biUnion.mp hr
  simpa [F.active_owner j u B hB] using B.roots_sub hrB

theorem owner_neighbors_eq_active_neighbors (F : PartialForest G groups) (j : I) (u : V) :
    G.neighborFinset u ∩ F.ownerVertices j =
      G.neighborFinset u ∩ (F.activeComponents j u).biUnion (fun B => B.tree.vertices) := by
  ext r
  constructor
  · intro hr
    obtain ⟨hu, hrC⟩ := Finset.mem_inter.mp hr
    obtain ⟨B, hB, hrB⟩ := Finset.mem_biUnion.mp hrC
    exact Finset.mem_inter.mpr ⟨hu, Finset.mem_biUnion.mpr
      ⟨B, Finset.mem_filter.mpr ⟨hB, ⟨r, Finset.mem_inter.mpr ⟨hu, hrB⟩⟩⟩, hrB⟩⟩
  · intro hr
    obtain ⟨hu, hrC⟩ := Finset.mem_inter.mp hr
    obtain ⟨B, hB, hrB⟩ := Finset.mem_biUnion.mp hrC
    exact Finset.mem_inter.mpr ⟨hu, Finset.mem_biUnion.mpr
      ⟨B, (Finset.mem_filter.mp hB).1, hrB⟩⟩

theorem active_pruned_tree (F : PartialForest G groups) (j : I) (u : V) (hu : u ∉ F.vertices)
    (hactive : (F.activeComponents j u).Nonempty) :
    ∃ T : TerminalTree G ((F.activeComponents j u).biUnion (fun B => B.roots)),
      (∀ B ∈ F.components \ F.activeComponents j u, Disjoint T.vertices B.tree.vertices) ∧
      T.vertices.card + (G.neighborFinset u ∩ F.ownerVertices j).card ≤
        ((F.activeComponents j u).biUnion (fun B => B.tree.vertices)).card + 1 +
          ((F.activeComponents j u).biUnion (fun B => B.roots)).card := by
  let A := (F.activeComponents j u).biUnion (fun B => B.tree.vertices)
  let R := (F.activeComponents j u).biUnion (fun B => B.roots)
  have hR : R.Nonempty := by
    obtain ⟨B, hB⟩ := hactive
    obtain ⟨r, hr⟩ := B.tree.terminal_nonempty
    exact ⟨r, Finset.mem_biUnion.mpr ⟨B, hB, hr⟩⟩
  have hA : A ⊆ F.vertices := by
    intro r hr
    obtain ⟨B, hB, hrB⟩ := Finset.mem_biUnion.mp hr
    exact F.component_subset B (F.active_subset j u hB) hrB
  have hex (r : R) : Nonempty (FirstNeighborPath G A u r.val) := by
    obtain ⟨B, hB, hrB⟩ := Finset.mem_biUnion.mp r.property
    have hact := (Finset.mem_filter.mp hB).2
    obtain ⟨z, hz⟩ := hact
    obtain ⟨huZ, hzB⟩ := Finset.mem_inter.mp hz
    obtain ⟨p⟩ := exists_firstNeighborPath B.tree.vertices u r.val (B.tree.contains hrB) B.tree.connected
      ⟨z, hzB, (G.mem_neighborFinset u z).mp huZ⟩
    refine ⟨{ p with subset := ?_ }⟩
    intro v hv
    exact Finset.mem_biUnion.mpr ⟨B, hB, p.subset hv⟩
  let paths : ∀ r : R, FirstNeighborPath G A u r.val := fun r => (hex r).some
  obtain ⟨T, hT, hcard⟩ := exists_pruned_terminalTree hR (fun h => hu (hA h)) paths
  refine ⟨T, ?_, ?_⟩
  · intro B hB
    obtain ⟨hBF, hBA⟩ := Finset.mem_sdiff.mp hB
    apply Finset.disjoint_left.mpr
    intro r hrT hrB
    rcases Finset.mem_insert.mp (hT hrT) with hrU | hrA
    · subst r
      exact hu (F.component_subset B hBF hrB)
    · obtain ⟨D, hD, hrD⟩ := Finset.mem_biUnion.mp hrA
      have hne : D ≠ B := by intro h; exact hBA (h ▸ hD)
      exact Finset.disjoint_left.mp (F.disjoint D (F.active_subset j u hD) B hBF hne) hrD hrB
  · rwa [F.owner_neighbors_eq_active_neighbors j u]

theorem IsMinimum.active_neighbor_bound (F : PartialForest G groups) {bound : ℕ}
    (hF : F.IsMinimum bound) (j : I) (u : V) (hu : u ∉ F.vertices) :
    (G.neighborFinset u ∩ F.ownerVertices j).card ≤
      ((F.activeComponents j u).biUnion (fun B => B.roots)).card + 1 := by
  by_cases hactive : (F.activeComponents j u).Nonempty
  · obtain ⟨T, havoid, hcard⟩ := F.active_pruned_tree j u hu hactive
    have hmin := hF.merge_order_obstruction F j (F.activeComponents j u) (F.active_subset j u)
      (F.active_owner j u) T havoid (Finset.card_pos.mpr hactive)
    omega
  · have he : F.activeComponents j u = ∅ := Finset.not_nonempty_iff_eq_empty.mp hactive
    simp [F.owner_neighbors_eq_active_neighbors j u, he]

theorem IsMinimum.multiple_active_neighbor_bound (F : PartialForest G groups) {bound : ℕ}
    (hF : F.IsMinimum bound) (j : I) (u : V) (hu : u ∉ F.vertices)
    (hactive : 2 ≤ (F.activeComponents j u).card) :
    (G.neighborFinset u ∩ F.ownerVertices j).card ≤
      ((F.activeComponents j u).biUnion (fun B => B.roots)).card := by
  obtain ⟨T, havoid, hcard⟩ := F.active_pruned_tree j u hu
    (Finset.card_pos.mp (by omega))
  have hmin := hF.merge_component_obstruction F j (F.activeComponents j u) (F.active_subset j u)
    (F.active_owner j u) T havoid hactive
  omega

assert_no_sorry active_pruned_tree
assert_no_sorry IsMinimum.active_neighbor_bound
assert_no_sorry IsMinimum.multiple_active_neighbor_bound
#print axioms IsMinimum.multiple_active_neighbor_bound

end HadwigerConstant.Knitting.PartialForest
