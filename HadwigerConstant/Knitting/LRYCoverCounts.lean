import HadwigerConstant.Knitting.LRYRegions

/-!
# The degree and common-neighbour counts for the LRY covering argument

All counts use actual graph neighbourhoods and disjoint finite supports.
An outside vertex missing the right region and an old right neighbour
leave the left first layer, their two outside neighbourhoods and the two
vertices themselves disjoint. The degree hypothesis then forces an
eligible common-neighbour excess in an owner forest.
-/

set_option autoImplicit false
namespace HadwigerConstant.Knitting

open scoped Classical
universe u v
variable {V : Type u} [Fintype V] {I : Type v} [Fintype I]
  {G : SimpleGraph V} {groups : I → Finset V}

namespace PartialForest

omit [Fintype V] in
theorem inter_card_eq_sum (F : PartialForest G groups) (X : Finset V) :
    (X ∩ F.vertices).card = ∑ i, (X ∩ F.ownerVertices i).card := by
  rw [F.vertices_eq_owner_union]
  have heq : X ∩ Finset.univ.biUnion F.ownerVertices =
      Finset.univ.biUnion (fun i => X ∩ F.ownerVertices i) := by
    ext a
    simp only [Finset.mem_inter, Finset.mem_biUnion, Finset.mem_univ, true_and]
    tauto
  rw [heq]
  exact Finset.card_biUnion (fun i _ j _ hij =>
    (F.owner_vertices_disjoint hij).mono Finset.inter_subset_right Finset.inter_subset_right)

omit [Fintype V] in
theorem exists_owner_excess (F : PartialForest G groups) (X : Finset V) (k : ℕ)
    (hk : ∑ i, (groups i).card = k) (hmany : k + 1 ≤ (X ∩ F.vertices).card) :
    ∃ j, (groups j).card + 1 ≤ (X ∩ F.ownerVertices j).card := by
  by_contra h
  have heach (j : I) : (X ∩ F.ownerVertices j).card ≤ (groups j).card := by
    by_contra hn
    exact h ⟨j, by omega⟩
  have hsum := Finset.sum_le_sum (s := Finset.univ) (fun j _ => heach j)
  rw [← F.inter_card_eq_sum X, hk] at hsum
  omega

end PartialForest
namespace LRY.Configuration

variable (C : Configuration G groups)

omit [Fintype I] in
lemma side_of_adj_first (z a b : V) (ha : a ∈ C.first z)
    (hb : b ∉ C.forest.vertices) (hab : G.Adj a b) : b ∈ C.side z := by
  by_cases hfirst : b ∈ C.first z
  · exact Finset.mem_union_left _ hfirst
  · exact Finset.mem_union_right _ ((C.mem_second z b).mpr ⟨hfirst, hb, a, ha, hab⟩)

omit [Fintype I] in
/-- The literal disjoint outside packing in the primary Lemma 5 count. -/
theorem outside_packing (houtside : 6 ≤ (Finset.univ \ C.forest.vertices).card)
    (w : V) (hwF : w ∉ C.forest.vertices) (hw : w ∉ C.regions)
    (hnoR : ∀ b ∈ C.side C.y, ¬ G.Adj w b) (u : V) (hu : u ∈ C.first C.y) :
    (C.first C.x).card + (G.neighborFinset w \ C.forest.vertices).card +
      (G.neighborFinset u \ C.forest.vertices).card + 2 ≤
        (Finset.univ \ C.forest.vertices).card := by
  let A := C.first C.x
  let W := G.neighborFinset w \ C.forest.vertices
  let U := G.neighborFinset u \ C.forest.vertices
  have huR : u ∈ C.side C.y := Finset.mem_union_left _ hu
  have huF := ((C.mem_first C.y u).mp hu).2
  have hnotL : w ∉ C.side C.x := by
    intro h
    exact hw (C.regions_eq_sides ▸ Finset.mem_union_left _ h)
  have hwA : w ∉ A := fun h => hnotL (Finset.mem_union_left _ h)
  have hwu : w ≠ u := by
    intro h
    exact hw (C.regions_eq_sides ▸ Finset.mem_union_right _ (h ▸ huR))
  have hwuAdj : ¬ G.Adj w u := hnoR u huR
  have hUR : U ⊆ C.side C.y := by
    intro a ha
    obtain ⟨haN, haF⟩ := Finset.mem_sdiff.mp ha
    exact C.side_of_adj_first C.y u a hu haF ((G.mem_neighborFinset u a).mp haN)
  have hAL : A ⊆ C.side C.x := fun _ h => Finset.mem_union_left _ h
  have hAW : Disjoint A W := by
    apply Finset.disjoint_left.mpr
    intro a haA haW
    exact C.no_first_neighbor_outside_side C.x w hwF hnotL haA
      ((G.mem_neighborFinset w a).mp (Finset.mem_sdiff.mp haW).1).symm
  have hAU : Disjoint A U :=
    (C.sides_disjoint houtside).mono hAL hUR
  have hWU : Disjoint W U := by
    apply Finset.disjoint_left.mpr
    intro a haW haU
    exact hnoR a (hUR haU) ((G.mem_neighborFinset w a).mp (Finset.mem_sdiff.mp haW).1)
  have hAWU : Disjoint (A ∪ W) U := Finset.disjoint_union_left.mpr ⟨hAU, hWU⟩
  have hpair : Disjoint (A ∪ W ∪ U) ({w, u} : Finset V) := by
    apply Finset.disjoint_left.mpr
    intro a ha hp
    rcases Finset.mem_insert.mp hp with rfl | hp
    · rcases Finset.mem_union.mp ha with ha | ha
      · rcases Finset.mem_union.mp ha with ha | ha
        · exact hwA ha
        · exact (G.loopless.irrefl _) ((G.mem_neighborFinset _ _).mp (Finset.mem_sdiff.mp ha).1)
      · exact hwuAdj ((G.mem_neighborFinset u _).mp (Finset.mem_sdiff.mp ha).1).symm
    · have hau := Finset.mem_singleton.mp hp
      subst a
      rcases Finset.mem_union.mp ha with ha | ha
      · rcases Finset.mem_union.mp ha with ha | ha
        · exact Finset.disjoint_left.mp (C.sides_disjoint houtside) (hAL ha) huR
        · exact hwuAdj ((G.mem_neighborFinset w u).mp (Finset.mem_sdiff.mp ha).1)
      · exact (G.loopless.irrefl u) ((G.mem_neighborFinset u u).mp (Finset.mem_sdiff.mp ha).1)
  have hsub : (A ∪ W ∪ U) ∪ {w, u} ⊆ Finset.univ \ C.forest.vertices := by
    intro a ha
    refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, ?_⟩
    rcases Finset.mem_union.mp ha with ha | ha
    · rcases Finset.mem_union.mp ha with ha | ha
      · rcases Finset.mem_union.mp ha with ha | ha
        · exact ((C.mem_first C.x a).mp ha).2
        · exact (Finset.mem_sdiff.mp ha).2
      · exact (Finset.mem_sdiff.mp ha).2
    · rcases Finset.mem_insert.mp ha with rfl | ha
      · exact hwF
      · exact Finset.mem_singleton.mp ha ▸ huF
  have hc := Finset.card_le_card hsub
  rw [Finset.card_union_of_disjoint hpair, Finset.card_union_of_disjoint hAWU,
    Finset.card_union_of_disjoint hAW, Finset.card_pair hwu] at hc
  exact hc

omit [Fintype I] in
/-- The primary proof's common-neighbour lower bound follows from the
actual disjoint packing and the two minimum-degree inequalities. -/
theorem common_neighbors_cover_lower (k : ℕ)
    (hdegree : ∀ v, Fintype.card V + k ≤ 2 * G.degree v + 2)
    (houtside : 6 ≤ (Finset.univ \ C.forest.vertices).card)
    (w : V) (hwF : w ∉ C.forest.vertices) (hw : w ∉ C.regions)
    (hnoR : ∀ b ∈ C.side C.y, ¬ G.Adj w b) (u : V) (hu : u ∈ C.first C.y) :
    k + (C.first C.x).card ≤
      ((G.neighborFinset w ∩ G.neighborFinset u) ∩ C.forest.vertices).card := by
  have hpack := C.outside_packing houtside w hwF hw hnoR u hu
  have hwpart := C.degree_decomposition w
  have hupart := C.degree_decomposition u
  have hdw := hdegree w
  have hdu := hdegree u
  have htotal := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ C.forest.vertices)
  rw [Finset.card_univ] at htotal
  change (Finset.univ \ C.forest.vertices).card + C.forest.order = Fintype.card V at htotal
  let W := G.neighborFinset w ∩ C.forest.vertices
  let U := G.neighborFinset u ∩ C.forest.vertices
  have hsub : W ∪ U ⊆ C.forest.vertices := by
    intro a ha
    rcases Finset.mem_union.mp ha with ha | ha
    · exact (Finset.mem_inter.mp ha).2
    · exact (Finset.mem_inter.mp ha).2
  have hc := Finset.card_le_card hsub
  have hsum := Finset.card_union_add_card_inter W U
  have hinter : W ∩ U = (G.neighborFinset w ∩ G.neighborFinset u) ∩ C.forest.vertices := by
    ext a
    simp only [W, U, Finset.mem_inter]
    tauto
  rw [hinter] at hsum
  change (W ∪ U).card ≤ C.forest.order at hc
  change G.degree w = W.card + _ at hwpart
  change G.degree u = U.card + _ at hupart
  omega

end LRY.Configuration
end HadwigerConstant.Knitting
