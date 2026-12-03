import HadwigerConstant.Linkage.OneSidedDegree
import HadwigerConstant.Linkage.DegreeLinkedInput
import HadwigerConstant.Graph.ClosedNeighbourhood
import HadwigerConstant.Districts.InducedCounts

/-! # The linked-closure alternative of TW Claim4.10 in a fixed orientation -/

set_option autoImplicit false
namespace HadwigerConstant.Linkage.ThomasWollan.Partial
open Graph Paths
open scoped Classical
universe u
variable {V : Type u} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {k bound : ℕ}
variable {ends : Fin k → Bool → V} {L : Partial G ends bound} {i : Fin k}

lemma IsMinimum.T_closure_avoids_s_neighbors (hL : L.IsMinimum) (hi : L.route i = none)
    (hbound : 5 ≤ bound) : Disjoint (L.sideClosure i true) (G.neighborFinset (ends i false)) := by
  apply Finset.disjoint_left.mpr
  intro v hvT hvN
  obtain ⟨K, hLK, hvK⟩ := mem_sideClosure.mp hvT
  have hK := hLK.target_minimum hL
  have hiK := hLK.target_unresolved hi
  have hvOut := K.side_outside i true hvK
  have hvFirst : v ∈ K.firstNeighbors i false := Finset.mem_sdiff.mpr ⟨hvN, hvOut⟩
  have hvS := K.firstNeighbors_subset_side i false hvFirst
  exact Finset.disjoint_left.mp (hK.sides_disjoint_anticomplete hbound i hiK).1 hvS hvK

/-- The non-heavy branch of Claim4.10 gives an actual linked induced
closure. Both heavy-path and doubled-degree arguments are already proved. -/
theorem NoBothSides.linked_T_closure (hNoBoth : NoBothSides G ends bound)
    (hL : L.IsMinimum) (hi : L.route i = none)
    (hcriterion : DegreeLinkedStatement.{u}) (hk : 2 ≤ k)
    (hupper : bound ≤ 5) (hbound : 5 ≤ bound)
    (hinj : Function.Injective (Function.uncurry ends))
    (horder : Fintype.card V ≤ 10 * k) (hdegree : ∀ v, 5 * k ≤ G.degree v)
    (hS : L.side i false = ∅) (hT : (L.side i true).Nonempty) :
    Linked (G.induce (L.sideClosure i true : Set V)) k := by
  let R := L.sideClosure i true
  obtain ⟨v0, hv0⟩ := hT
  have hv0R : v0 ∈ R := L.side_subset_closure i true hv0
  letI : Nonempty (R : Set V) := ⟨⟨v0, hv0R⟩⟩
  obtain ⟨v, hvmin⟩ := (G.induce (R : Set V)).exists_minimal_degree_vertex
  obtain ⟨K, hLK, hvK⟩ := mem_sideClosure.mp v.property
  have hK := hLK.target_minimum hL
  have hiK := hLK.target_unresolved hi
  have hKS : K.side i false = ∅ := Finset.card_eq_zero.mp (by
    rw [hLK.side_cards hbound hinj horder hdegree false, hS, Finset.card_empty])
  have hd := hNoBoth.T_closure_degree_lower hK hupper hbound hinj horder hdegree i hiK hKS v.val hvK
  rw [hLK.side_closure_eq hbound hinj horder hdegree true] at hd
  have hdeg : (G.induce (R : Set V)).degree v = (G.neighborFinset v.val ∩ R).card := Graph.degree_induce_finset G R v
  have hmindeg : 7 * k ≤ 2 * (G.induce (R : Set V)).minDegree := by
    rw [hvmin, hdeg]
    exact hd
  have hdisj : Disjoint R (G.neighborFinset (ends i false)) := hL.T_closure_avoids_s_neighbors hi hbound
  have hunion := Finset.card_le_univ (R ∪ G.neighborFinset (ends i false))
  rw [Finset.card_union_of_disjoint hdisj, G.card_neighborFinset_eq_degree] at hunion
  have hroot := hdegree (ends i false)
  have hRupper : R.card ≤ 5 * k := by omega
  have hn : 3 * k ≤ Fintype.card (R : Set V) := by
    have hlt := (G.induce (R : Set V)).degree_lt_card_verts v
    have hle := (G.induce (R : Set V)).minDegree_le_degree v
    omega
  apply hcriterion (R : Set V) (G.induce (R : Set V)) k hk hn
  · intro _
    have hc : Fintype.card (R : Set V) = R.card := Districts.Mader.card_induced_finset R
    have hh : Fintype.card (R : Set V) + 2 * k ≤ 2 * (G.induce (R : Set V)).minDegree + 3 := by omega
    convert hh using 1
    congr 2
  · intro _
    have hc : Fintype.card (R : Set V) = R.card := Districts.Mader.card_induced_finset R
    have hh : Fintype.card (R : Set V) + 5 * k ≤ 3 * (G.induce (R : Set V)).minDegree + 5 := by omega
    convert hh using 1
    congr 2

end HadwigerConstant.Linkage.ThomasWollan.Partial
