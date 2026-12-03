import HadwigerConstant.Knitting.LRYCover
import HadwigerConstant.Knitting.LRYOutermost

/-!
# The final common-neighbour excess in Liu--Rolek--Yu

The outside graph is covered by two disjoint anticomplete regions. A
vertex from each region loses all neighbours in the opposite region.
The two degree inequalities therefore force at least k common forest
neighbours. None belongs to the distinguished owner, so some other
owner has strictly more common neighbours than terminals.
-/

set_option autoImplicit false
namespace HadwigerConstant.Knitting.LRY

open scoped Classical
universe u v
variable {V : Type u} [Fintype V] {I : Type v} [Fintype I]
  {G : SimpleGraph V} {groups : I → Finset V}

namespace Configuration
variable (C : Configuration G groups)

omit [Fintype I] in
lemma outside_neighbors_left (houtside : 6 ≤ (Finset.univ \ C.forest.vertices).card)
    (hcover : Finset.univ \ C.forest.vertices = C.regions)
    {u : V} (hu : u ∈ C.side C.x) :
    G.neighborFinset u \ C.forest.vertices ⊆ (C.side C.x).erase u := by
  intro a ha
  obtain ⟨haN, haF⟩ := Finset.mem_sdiff.mp ha
  have hua := (G.mem_neighborFinset u a).mp haN
  have hareg : a ∈ C.regions := hcover ▸ Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, haF⟩
  rw [C.regions_eq_sides] at hareg
  have haL : a ∈ C.side C.x := by
    rcases Finset.mem_union.mp hareg with haL | haR
    · exact haL
    · exact (C.no_side_edge houtside hu haR hua).elim
  exact Finset.mem_erase.mpr ⟨hua.ne.symm, haL⟩

omit [Fintype I] in
/-- The exact common-forest-neighbour count after the two regions cover. -/
theorem common_neighbors_final_lower (k : ℕ)
    (hdegree : ∀ v, Fintype.card V + k ≤ 2 * G.degree v + 2)
    (houtside : 6 ≤ (Finset.univ \ C.forest.vertices).card)
    (hcover : Finset.univ \ C.forest.vertices = C.regions)
    {u v : V} (hu : u ∈ C.side C.x) (hv : v ∈ C.side C.y) :
    k ≤ ((G.neighborFinset u ∩ G.neighborFinset v) ∩ C.forest.vertices).card := by
  have hdu := Finset.card_le_card (C.outside_neighbors_left houtside hcover hu)
  have hswapcover : Finset.univ \ C.swap.forest.vertices = C.swap.regions := by rwa [C.swap_regions]
  have hdv := Finset.card_le_card (C.swap.outside_neighbors_left houtside hswapcover hv)
  have hL := Finset.card_erase_add_one hu
  have hR := Finset.card_erase_add_one hv
  change (G.neighborFinset v \ C.forest.vertices).card ≤ ((C.side C.y).erase v).card at hdv
  have hcards : (C.side C.x).card + (C.side C.y).card = (Finset.univ \ C.forest.vertices).card := by
    rw [hcover, C.regions_eq_sides, Finset.card_union_of_disjoint (C.sides_disjoint houtside)]
  have htotal := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ C.forest.vertices)
  rw [Finset.card_univ] at htotal
  change (Finset.univ \ C.forest.vertices).card + C.forest.order = Fintype.card V at htotal
  have hupart := C.degree_decomposition u
  have hvpart := C.degree_decomposition v
  have hmindegu := hdegree u
  have hmindegv := hdegree v
  let U := G.neighborFinset u ∩ C.forest.vertices
  let W := G.neighborFinset v ∩ C.forest.vertices
  have hsub : U ∪ W ⊆ C.forest.vertices := by
    intro a ha
    rcases Finset.mem_union.mp ha with ha | ha
    · exact (Finset.mem_inter.mp ha).2
    · exact (Finset.mem_inter.mp ha).2
  have hc := Finset.card_le_card hsub
  have hsum := Finset.card_union_add_card_inter U W
  have hinter : U ∩ W = (G.neighborFinset u ∩ G.neighborFinset v) ∩ C.forest.vertices := by
    ext a
    simp only [U, W, Finset.mem_inter]
    tauto
  rw [hinter] at hsum
  change (U ∪ W).card ≤ C.forest.order at hc
  change G.degree u = U.card + _ at hupart
  change G.degree v = W.card + _ at hvpart
  omega

/-- The distinguished owner contains no common neighbour. Its positive
terminal count forces a strict excess in some other owner. -/
theorem exists_final_owner_excess (k : ℕ) (hk : ∑ i, (groups i).card = k)
    (hdegree : ∀ v, Fintype.card V + k ≤ 2 * G.degree v + 2)
    (houtside : 6 ≤ (Finset.univ \ C.forest.vertices).card)
    (hcover : Finset.univ \ C.forest.vertices = C.regions)
    {u v : V} (hu : u ∈ C.side C.x) (hv : v ∈ C.side C.y) :
    ∃ j, (groups j).card + 1 ≤
      ((G.neighborFinset u ∩ G.neighborFinset v) ∩ C.forest.ownerVertices j).card := by
  let X := G.neighborFinset u ∩ G.neighborFinset v
  have hlower := C.common_neighbors_final_lower k hdegree houtside hcover hu hv
  change k ≤ (X ∩ C.forest.vertices).card at hlower
  have hzero : (X ∩ C.forest.ownerVertices C.left.owner).card = 0 := by
    apply Finset.card_eq_zero.mpr
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro z hz
    obtain ⟨hzX, hzowner⟩ := Finset.mem_inter.mp hz
    obtain ⟨hzu, hzv⟩ := Finset.mem_inter.mp hzX
    exact C.no_common_distinguished_owner houtside hu hv hzowner
      ((G.mem_neighborFinset u z).mp hzu) ((G.mem_neighborFinset v z).mp hzv)
  by_contra h
  have heach (j : I) : (X ∩ C.forest.ownerVertices j).card ≤ (groups j).card := by
    by_contra hn
    apply h
    refine ⟨j, ?_⟩
    change (groups j).card + 1 ≤ (X ∩ C.forest.ownerVertices j).card
    omega
  have hstrict : (X ∩ C.forest.ownerVertices C.left.owner).card < (groups C.left.owner).card := by
    rw [hzero]
    have hp := C.distinguished_owner_large
    omega
  have hsum := Finset.sum_lt_sum (fun j (_ : j ∈ (Finset.univ : Finset I)) => heach j)
    ⟨C.left.owner, Finset.mem_univ _, hstrict⟩
  rw [← C.forest.inter_card_eq_sum X, hk] at hsum
  omega

end Configuration
end HadwigerConstant.Knitting.LRY
