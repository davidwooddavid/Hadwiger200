import HadwigerConstant.Arithmetic.DegreeLinkedBounds
import HadwigerConstant.Graph.ClosedNeighbourhood

/-! # Actual vertex and minimum-degree counts after deleting two vertices -/
set_option autoImplicit false
namespace HadwigerConstant.Linkage.DegreeCriterion
open Graph
open scoped Classical
universe u
variable {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V)

def awayTwo (u v : V) : Set V := {x | x ≠ u ∧ x ≠ v}

lemma awayTwo_toFinset (u v : V) : (awayTwo u v).toFinset = Finset.univ \ {u, v} := by
  ext x
  simp only [awayTwo, Set.mem_toFinset, Set.mem_setOf_eq, Finset.mem_sdiff,
    Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton, not_or]

lemma card_awayTwo (u v : V) (huv : u ≠ v) :
    Fintype.card (awayTwo u v) + 2 = Fintype.card V := by
  have hc : Fintype.card (awayTwo u v) = (Finset.univ \ {u, v} : Finset V).card :=
    Fintype.card_of_subtype _ (by intro x; simp only [awayTwo, Set.mem_setOf_eq,
      Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton, not_or])
  have hs := Finset.card_sdiff_add_card_inter (Finset.univ : Finset V) {u, v}
  rw [Finset.univ_inter, Finset.card_pair huv, Finset.card_univ] at hs
  rwa [hc]

lemma degree_awayTwo (u v : V) (x : awayTwo u v) :
    (G.induce (awayTwo u v)).degree x = (G.neighborFinset x.val \ {u, v}).card := by
  have hh := congrArg Finset.card (G.map_neighborFinset_induce (s := awayTwo u v) x)
  rw [Finset.card_map, SimpleGraph.card_neighborFinset_eq_degree] at hh
  have he : G.neighborFinset x.val ∩ (awayTwo u v).toFinset = G.neighborFinset x.val \ {u, v} := by
    rw [awayTwo_toFinset]
    ext y
    simp only [Finset.mem_inter, Finset.mem_sdiff, Finset.mem_univ, true_and]
  exact hh.trans (congrArg Finset.card he)

lemma degree_le_awayTwo_add_two (u v : V) (x : awayTwo u v) :
    G.degree x.val ≤ (G.induce (awayTwo u v)).degree x + 2 := by
  have hs := Finset.card_sdiff_add_card_inter (G.neighborFinset x.val) {u, v}
  have hsmall : (G.neighborFinset x.val ∩ {u, v}).card ≤ 2 :=
    (Finset.card_le_card Finset.inter_subset_right).trans ((Finset.card_insert_le _ _).trans (by simp))
  rw [G.card_neighborFinset_eq_degree, ← degree_awayTwo] at hs
  omega

lemma minDegree_le_awayTwo_add_two (u v : V) [Nonempty (awayTwo u v)] :
    G.minDegree ≤ (G.induce (awayTwo u v)).minDegree + 2 := by
  obtain ⟨x, hx⟩ := (G.induce (awayTwo u v)).exists_minimal_degree_vertex
  have hg := G.minDegree_le_degree x.val
  have hd := degree_le_awayTwo_add_two G u v x
  rw [← hx] at hd
  omega

/-- The actual graph after an adjacent pair is removed satisfies the
inductive KKY degree thresholds for one fewer prescribed pair. -/
theorem condition_awayTwo (u v : V) (huv : u ≠ v) (k : ℕ) (hk : 2 ≤ k)
    (h : Arithmetic.DegreeLinked.Condition (Fintype.card V) k G.minDegree) :
    Arithmetic.DegreeLinked.Condition (Fintype.card (awayTwo u v)) (k - 1)
      (G.induce (awayTwo u v)).minDegree := by
  have hc := card_awayTwo (V := V) u v huv
  have hn : 0 < Fintype.card (awayTwo u v) := by have := h.1; omega
  letI : Nonempty (awayTwo u v) := Fintype.card_pos_iff.mp hn
  exact Arithmetic.DegreeLinked.adjacent_pair_reduction h hc.symm (by omega)
    (minDegree_le_awayTwo_add_two G u v)

end HadwigerConstant.Linkage.DegreeCriterion
