import HadwigerConstant.Knitting.PartialForestNeighbors

/-!
# The exact per-owner neighbour bound in the partial-forest proof

The replacement tree is constructed by shortest terminal-to-neighbour
paths. The two minimisation criteria yield the sharper bound for a
disconnected owner forest. One-terminal parts are handled by the actual
minimal-tree support, rather than by an extra degree hypothesis.
-/

set_option autoImplicit false

namespace HadwigerConstant.Knitting.PartialForest

open scoped Classical

universe u v
variable {V : Type u} [Fintype V] {I : Type v} {G : SimpleGraph V} {groups : I → Finset V}

omit [Fintype V] in
theorem small_terminal_tree_subset {R : Finset V} (T : TerminalTree G R) (hR : R.card ≤ 1) :
    T.vertices ⊆ R := by
  obtain ⟨r, hr⟩ := T.terminal_nonempty
  have heq : R = {r} := Finset.eq_singleton_iff_unique_mem.mpr
    ⟨hr, fun x hx => Finset.card_le_one.mp hR x hx r hr⟩
  apply T.minimal R T.contains (Finset.Subset.refl _)
  rw [heq]
  exact connected_finset_singleton r

omit [Fintype V] in
theorem owner_vertices_subset_of_card_le_one (F : PartialForest G groups) (j : I)
    (hj : (groups j).card ≤ 1) : F.ownerVertices j ⊆ groups j := by
  intro r hr
  obtain ⟨B, hB, hrB⟩ := Finset.mem_biUnion.mp hr
  have howner := (Finset.mem_filter.mp hB).2
  have hroots : B.roots ⊆ groups j := by simpa only [howner] using B.roots_sub
  exact hroots (small_terminal_tree_subset B.tree ((Finset.card_le_card hroots).trans hj) hrB)

theorem active_roots_strict_of_inactive (F : PartialForest G groups) (j : I) (u : V)
    (B : ForestPiece G groups) (hB : B ∈ F.ownerComponents j) (hnot : B ∉ F.activeComponents j u) :
    ((F.activeComponents j u).biUnion (fun D => D.roots)).card < (groups j).card := by
  have hBF := (Finset.mem_filter.mp hB).1
  have howner := (Finset.mem_filter.mp hB).2
  obtain ⟨r, hr⟩ := B.tree.terminal_nonempty
  have hrG : r ∈ groups j := by simpa only [howner] using B.roots_sub hr
  have hrnot : r ∉ (F.activeComponents j u).biUnion (fun D => D.roots) := by
    intro h
    obtain ⟨D, hD, hrD⟩ := Finset.mem_biUnion.mp h
    have hne : D ≠ B := fun h => hnot (h ▸ hD)
    exact Finset.disjoint_left.mp (F.disjoint D (F.active_subset j u hD) B hBF hne)
      (D.tree.contains hrD) (B.tree.contains hr)
  apply Finset.card_lt_card
  apply Finset.ssubset_iff_subset_ne.mpr
  refine ⟨F.active_roots_subset j u, ?_⟩
  intro heq
  exact hrnot (heq.symm ▸ hrG)

/-- The displayed forest-neighbour bound in Section4, including its connected-part exception. -/
theorem IsMinimum.owner_neighbor_bound (F : PartialForest G groups) {bound : ℕ}
    (hF : F.IsMinimum bound) (j : I) (u : V) (hu : u ∉ F.vertices) :
    (G.neighborFinset u ∩ F.ownerVertices j).card ≤ (groups j).card +
      if (F.ownerComponents j).card = 1 ∧ 2 ≤ (groups j).card then 1 else 0 := by
  by_cases hsmall : (groups j).card ≤ 1
  · have hsub : G.neighborFinset u ∩ F.ownerVertices j ⊆ groups j :=
      fun _ h => F.owner_vertices_subset_of_card_le_one j hsmall (Finset.mem_inter.mp h).2
    have hc := Finset.card_le_card hsub
    have hfalse : ¬ ((F.ownerComponents j).card = 1 ∧ 2 ≤ (groups j).card) := by omega
    simpa only [if_neg hfalse, add_zero] using hc
  have hlarge : 2 ≤ (groups j).card := by omega
  have hp := Finset.card_le_card (F.active_roots_subset j u)
  by_cases hconnected : (F.ownerComponents j).card = 1
  · have hc := hF.active_neighbor_bound F j u hu
    simp only [hconnected, hlarge, and_self, ↓reduceIte]
    omega
  · have hfalse : ¬ ((F.ownerComponents j).card = 1 ∧ 2 ≤ (groups j).card) := by simp [hconnected]
    rw [if_neg hfalse, add_zero]
    by_cases hmany : 2 ≤ (F.activeComponents j u).card
    · exact (hF.multiple_active_neighbor_bound F j u hu hmany).trans hp
    · by_cases hnone : (F.activeComponents j u).card = 0
      · have he : F.activeComponents j u = ∅ := Finset.card_eq_zero.mp hnone
        simp [F.owner_neighbors_eq_active_neighbors j u, he]
      · have hnot : ¬ F.ownerComponents j ⊆ F.activeComponents j u := by
          intro hs
          have hc := Finset.card_le_card hs
          have hr := Finset.card_le_card (Finset.filter_subset (fun B =>
            (G.neighborFinset u ∩ B.tree.vertices).Nonempty) (F.ownerComponents j))
          change (F.activeComponents j u).card ≤ (F.ownerComponents j).card at hr
          omega
        obtain ⟨B, hB, hBA⟩ := Finset.not_subset.mp hnot
        have hs := F.active_roots_strict_of_inactive j u B hB hBA
        have hc := hF.active_neighbor_bound F j u hu
        omega

assert_no_sorry IsMinimum.owner_neighbor_bound
#print axioms IsMinimum.owner_neighbor_bound

end HadwigerConstant.Knitting.PartialForest
