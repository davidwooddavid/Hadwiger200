import HadwigerConstant.Graph.ContractionCounts

/-!
# The dense closed neighbourhood in the knitting proof

Section4 uses the common-neighbour bounds around a non-root vertex of
degree at most 2lambda. These exact induced-degree identities produce the
stated neighbourhood order and minimum degree, with the centre included.
-/

set_option autoImplicit false
namespace HadwigerConstant.Graph

open scoped Classical
universe u
variable {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V)

noncomputable def closedNeighbourhood (v : V) : Finset V := insert v (G.neighborFinset v)

@[simp] lemma mem_closedNeighbourhood (v w : V) :
    w ∈ closedNeighbourhood G v ↔ w = v ∨ G.Adj v w := by
  simp [closedNeighbourhood]

lemma closedNeighbourhood_card (v : V) : (closedNeighbourhood G v).card = G.degree v + 1 := by
  rw [closedNeighbourhood, Finset.card_insert_of_notMem (by simp), G.card_neighborFinset_eq_degree]

/-- The induced-degree formula on a specified finite vertex set, expressed
with ambient finite neighbours so that all counts are explicit. -/
lemma degree_induce_finset (A : Finset V) (x : (A : Set V)) :
    (G.induce (A : Set V)).degree x = (G.neighborFinset x.val ∩ A).card := by
  have h := congrArg Finset.card (G.map_neighborFinset_induce (s := (A : Set V)) x)
  rw [degree_eq_nat_card_neighborSet]
  simpa only [Finset.card_map, SimpleGraph.card_neighborFinset_eq_degree,
    degree_eq_nat_card_neighborSet, Finset.toFinset_coe] using h

/-- The centre keeps every one of its original neighbours. -/
lemma degree_closedNeighbourhood_centre (v : V) :
    (G.induce (closedNeighbourhood G v : Set V)).degree
      ⟨v, Finset.mem_insert_self _ _⟩ = G.degree v := by
  rw [degree_induce_finset]
  have hsub : G.neighborFinset v ⊆ closedNeighbourhood G v := Finset.subset_insert _ _
  rw [Finset.inter_eq_left.mpr hsub, G.card_neighborFinset_eq_degree]

/-- A neighbour of the centre keeps the centre and all their common
neighbours, with no repetition. This identity is exact. -/
lemma degree_closedNeighbourhood_neighbour (v : V) (x : (closedNeighbourhood G v : Set V))
    (hxv : G.Adj v x.val) :
    (G.induce (closedNeighbourhood G v : Set V)).degree x =
      (commonNeighbours G x.val v).card + 1 := by
  rw [degree_induce_finset]
  have heq : G.neighborFinset x.val ∩ closedNeighbourhood G v =
      insert v (commonNeighbours G x.val v) := by
    ext w
    by_cases hwv : w = v
    · subst w
      simp [hxv.symm]
    · simp only [Finset.mem_inter, SimpleGraph.mem_neighborFinset, mem_closedNeighbourhood,
        Finset.mem_insert, mem_commonNeighbours]
      tauto
  rw [heq, Finset.card_insert_of_notMem (by simp)]

/-- The actual induced graph has the order and degree bounds in the
paper's dense-neighbourhood display. The structural common-neighbour
and low-degree inputs remain explicit. -/
theorem dense_closedNeighbourhood (v : V) (mass s : ℕ)
    (hlower : mass + 1 ≤ G.degree v) (hupper : G.degree v ≤ 2 * mass)
    (hcommon : ∀ u, G.Adj v u → mass - s ≤ (commonNeighbours G u v).card) :
    Fintype.card (closedNeighbourhood G v : Set V) ≤ 2 * mass + 1 ∧
      mass - s + 1 ≤ (G.induce (closedNeighbourhood G v : Set V)).minDegree := by
  letI : Nonempty (closedNeighbourhood G v : Set V) := ⟨⟨v, Finset.mem_insert_self _ _⟩⟩
  constructor
  · have hc : Fintype.card (closedNeighbourhood G v : Set V) = (closedNeighbourhood G v).card := by
      rw [← Set.toFinset_card, Finset.toFinset_coe]
    rw [hc, closedNeighbourhood_card]
    omega
  · apply SimpleGraph.le_minDegree_of_forall_le_degree
    intro x
    by_cases hxv : x.val = v
    · have heq : x = (⟨v, Finset.mem_insert_self _ _⟩ : (closedNeighbourhood G v : Set V)) := Subtype.ext hxv
      subst x
      rw [degree_closedNeighbourhood_centre]
      omega
    · have hadj : G.Adj v x.val := (mem_closedNeighbourhood G v x.val).mp x.property |>.resolve_left hxv
      rw [degree_closedNeighbourhood_neighbour G v x hadj]
      exact Nat.add_le_add_right (hcommon x.val hadj) 1

end HadwigerConstant.Graph
