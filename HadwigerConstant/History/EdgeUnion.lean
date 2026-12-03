import HadwigerConstant.Deletion.CrossCounts

/-!
# Splitting the actual edges between two disjoint phases

The history charges interphase edges to their later ends. This exact
finite edge partition keeps internal and crossing counts separate.
-/

set_option autoImplicit false
namespace HadwigerConstant.History
open Graph Deletion
open scoped Classical
universe u
variable {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V)

theorem insideEdges_union (A B : Finset V) :
    insideEdges G (A ∪ B) = insideEdges G A ∪ insideEdges G B ∪
      (G.between (A : Set V) (B : Set V)).edgeFinset := by
  ext ⟨⟨v, w⟩⟩
  simp only [mem_insideEdges_pair, Finset.mem_union, SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet,
    SimpleGraph.between_adj, Finset.mem_coe]
  tauto

theorem insideEdges_disjoint (A B : Finset V) (hAB : Disjoint A B) :
    Disjoint (insideEdges G A) (insideEdges G B) := by
  apply Finset.disjoint_left.mpr
  rintro ⟨⟨v, w⟩⟩ hv hw
  exact Finset.disjoint_left.mp hAB (mem_insideEdges_pair G A v w |>.mp hv).2.1
    (mem_insideEdges_pair G B v w |>.mp hw).2.1

theorem crossEdges_disjoint_inside (A B : Finset V) (hAB : Disjoint A B) :
    Disjoint (insideEdges G A ∪ insideEdges G B)
      (G.between (A : Set V) (B : Set V)).edgeFinset := by
  apply Finset.disjoint_left.mpr
  rintro ⟨⟨v, w⟩⟩ hinside hcross
  have hcross'' : G.Adj v w ∧ (v ∈ A ∧ w ∈ B ∨ v ∈ B ∧ w ∈ A) := by
    simpa only [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet,
      SimpleGraph.between_adj, Finset.mem_coe] using hcross
  rcases Finset.mem_union.mp hinside with hA | hB
  · have hA' := (mem_insideEdges_pair G A v w).mp hA
    rcases hcross''.2 with h | h
    · exact Finset.disjoint_left.mp hAB hA'.2.2 h.2
    · exact Finset.disjoint_left.mp hAB hA'.2.1 h.1
  · have hB' := (mem_insideEdges_pair G B v w).mp hB
    rcases hcross''.2 with h | h
    · exact Finset.disjoint_left.mp hAB h.1 hB'.2.1
    · exact Finset.disjoint_left.mp hAB h.2 hB'.2.2

theorem edgeCount_union (A B : Finset V) (hAB : Disjoint A B) :
    edgeCount (G.induce ((A ∪ B : Finset V) : Set V)) =
      edgeCount (G.induce (A : Set V)) + edgeCount (G.induce (B : Set V)) + crossEdges G A B := by
  rw [← insideEdges_card G (A ∪ B), insideEdges_union G A B,
    Finset.card_union_of_disjoint (crossEdges_disjoint_inside G A B hAB),
    Finset.card_union_of_disjoint (insideEdges_disjoint G A B hAB),
    insideEdges_card G A, insideEdges_card G B]
  have he : (G.between (A : Set V) (B : Set V)).edgeFinset.card = crossEdges G A B := by
    simp only [crossEdges, edgeCount_eq_nat_card_edgeSet, SimpleGraph.edgeFinset,
      Set.toFinset_card, ← Nat.card_eq_fintype_card]
  rw [he]

assert_no_sorry insideEdges_union
assert_no_sorry insideEdges_disjoint
assert_no_sorry crossEdges_disjoint_inside
assert_no_sorry edgeCount_union
#print axioms edgeCount_union
end HadwigerConstant.History
