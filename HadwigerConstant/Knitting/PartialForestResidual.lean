import HadwigerConstant.Knitting.PartialForestResidualDegree

/-!
# The actual graph remaining after deleting the partial forest

The order bound leaves at least one vertex. Exact induced-degree
decomposition and the constructed m+a neighbour bound retain minimum
degree delta(H)-m-a in the remaining graph.
-/

set_option autoImplicit false

namespace HadwigerConstant.Knitting.PartialForest

open scoped Classical

universe u v
variable {V : Type u} [Fintype V] {I : Type v} {G : SimpleGraph V} {groups : I → Finset V}

noncomputable def remaining (F : PartialForest G groups) : Finset V := Finset.univ \ F.vertices

theorem remaining_order (F : PartialForest G groups) : F.remaining.card + F.order = Fintype.card V := by
  simpa only [remaining, order, Finset.card_univ] using
    Finset.card_sdiff_add_card_eq_card (Finset.subset_univ F.vertices)

theorem remaining_nonempty [Nonempty V] (F : PartialForest G groups) (horder : F.order ≤ G.minDegree) :
    F.remaining.Nonempty := by
  have hmin := G.minDegree_lt_card
  have hcard := F.remaining_order
  have hp : 0 < F.remaining.card := by omega
  exact Finset.card_pos.mp hp

variable [Fintype I]

theorem remaining_degree (F : PartialForest G groups) {bound m a s : ℕ}
    (hF : F.IsMinimum bound) (hadm : AdmissibleFamily groups a s)
    (hcount : ∑ i, (groups i).card ≤ m) (x : (F.remaining : Set V)) :
    G.minDegree - m - a ≤ (G.induce (F.remaining : Set V)).degree x := by
  rw [Graph.degree_induce_finset]
  have heq : G.neighborFinset x.val ∩ F.remaining = G.neighborFinset x.val \ F.vertices := by
    ext r
    simp [remaining]
  rw [heq]
  have hcard := Finset.card_sdiff_add_card_inter (G.neighborFinset x.val) F.vertices
  rw [G.card_neighborFinset_eq_degree] at hcard
  have hx : x.val ∉ F.vertices := (Finset.mem_sdiff.mp x.property).2
  have hbound := hF.total_neighbor_bound F hadm hcount x.val hx
  have hmin := G.minDegree_le_degree x.val
  omega

theorem remaining_minDegree [Nonempty V] (F : PartialForest G groups) {m a s : ℕ}
    (hF : F.IsMinimum G.minDegree) (hadm : AdmissibleFamily groups a s)
    (hcount : ∑ i, (groups i).card ≤ m) :
    G.minDegree - m - a ≤ (G.induce (F.remaining : Set V)).minDegree := by
  obtain ⟨v, hv⟩ := F.remaining_nonempty hF.1
  letI : Nonempty (F.remaining : Set V) := ⟨⟨v, hv⟩⟩
  apply SimpleGraph.le_minDegree_of_forall_le_degree
  exact F.remaining_degree hF hadm hcount

assert_no_sorry remaining_nonempty
assert_no_sorry remaining_minDegree
#print axioms remaining_minDegree

end HadwigerConstant.Knitting.PartialForest
