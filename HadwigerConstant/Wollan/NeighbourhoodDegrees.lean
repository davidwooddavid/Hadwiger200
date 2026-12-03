import HadwigerConstant.Wollan.Structure
import HadwigerConstant.Graph.ClosedNeighbourhood

/-!
# The actual neighbourhood degree bounds in Lemma8.8

The centre has degree greater than the real mass. Each non-root
neighbour keeps at least floor(mass)+1 neighbours. A root neighbour
loses at most the number of other roots in the common-neighbour bound.
These are degree statements in the actual induced closed neighbourhood.
-/

set_option autoImplicit false
namespace HadwigerConstant.Wollan
open Graph Knitting
open scoped Classical
universe u v
variable {W : Type v} [Fintype W] {F : SimpleGraph W} {mass : ℝ}

theorem otherRootNeighbours_card_le (C : FiniteRootedGraph.{u})
    {x v : C.Vertex} (hx : x ∈ C.roots) :
    (otherRootNeighbours (G := C.graph) C.roots x v).card + 1 ≤ C.roots.card := by
  have hsub : otherRootNeighbours (G := C.graph) C.roots x v ⊆ C.roots.erase x := by
    intro z hz
    obtain ⟨hne, hz⟩ := Finset.mem_erase.mp hz
    exact Finset.mem_erase.mpr ⟨hne, (Finset.mem_inter.mp hz).2⟩
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_erase_of_mem hx] at hcard
  have hpos := Finset.card_pos.mpr (show C.roots.Nonempty from ⟨x, hx⟩)
  omega

/-- Exact individual degree bounds before the two cases in8.8. -/
theorem closed_neighbourhood_degrees (C : FiniteRootedGraph.{u})
    (h : IsMinimal F mass C) (hsize : (C.roots.card : ℝ) ≤ mass)
    (v : C.Vertex) (hv : v ∉ C.roots) :
    mass < (C.graph.degree v : ℝ) ∧
      (∀ x : (closedNeighbourhood C.graph v : Set C.Vertex),
        Nat.floor mass - C.roots.card + 2 ≤
          (C.graph.induce (closedNeighbourhood C.graph v : Set C.Vertex)).degree x) ∧
      (∀ x : (closedNeighbourhood C.graph v : Set C.Vertex), x.val ∉ C.roots →
        Nat.floor mass + 1 ≤
          (C.graph.induce (closedNeighbourhood C.graph v : Set C.Vertex)).degree x) := by
  have hm0 : 0 ≤ mass := (Nat.cast_nonneg C.roots.card).trans hsize
  have hfloor : C.roots.card ≤ Nat.floor mass := (Nat.le_floor_iff hm0).mpr hsize
  have hdv := nonroot_degree_gt C h hm0 v hv
  have hfloorv : Nat.floor mass + 1 ≤ C.graph.degree v := by
    have hfl : (Nat.floor mass : ℝ) ≤ mass := Nat.floor_le hm0
    have hlt : (Nat.floor mass : ℝ) < C.graph.degree v := hfl.trans_lt hdv
    exact Nat.succ_le_of_lt (by exact_mod_cast hlt)
  have hR : 2 ≤ C.roots.card := h.1.roots_two_le
  refine ⟨hdv, ?_, ?_⟩
  · intro x
    by_cases hxeq : x.val = v
    · have heq : x = (⟨v, Finset.mem_insert_self _ _⟩ :
          (closedNeighbourhood C.graph v : Set C.Vertex)) := Subtype.ext hxeq
      subst x
      rw [degree_closedNeighbourhood_centre]
      omega
    have hvx : C.graph.Adj v x.val :=
      ((mem_closedNeighbourhood C.graph v x.val).mp x.property).resolve_left hxeq
    rw [degree_closedNeighbourhood_neighbour C.graph v x hvx]
    by_cases hxR : x.val ∈ C.roots
    · have hcommon := (common_neighbours_minimal_counterexample C h hm0 hvx.symm hv).2.2 hxR
      have hother := otherRootNeighbours_card_le C hxR (v := v)
      omega
    · have hcommon := (common_neighbours_minimal_counterexample C h hm0 hvx.symm hv).2.1 hxR
      omega
  · intro x hxR
    by_cases hxeq : x.val = v
    · have heq : x = (⟨v, Finset.mem_insert_self _ _⟩ :
          (closedNeighbourhood C.graph v : Set C.Vertex)) := Subtype.ext hxeq
      subst x
      rw [degree_closedNeighbourhood_centre]
      exact hfloorv
    have hvx : C.graph.Adj v x.val :=
      ((mem_closedNeighbourhood C.graph v x.val).mp x.property).resolve_left hxeq
    rw [degree_closedNeighbourhood_neighbour C.graph v x hvx]
    have hcommon := (common_neighbours_minimal_counterexample C h hm0 hvx.symm hv).2.1 hxR
    omega

end HadwigerConstant.Wollan
