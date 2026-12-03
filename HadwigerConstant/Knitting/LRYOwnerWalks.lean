import HadwigerConstant.Knitting.LRYRegions
import HadwigerConstant.Graph.ConnectedUnions

/-!
# Short walks through the distinguished owner forest

A walk may pass through additional components of the distinguished owner.
Every such component is included in the actual merge. Their trees all
meet the walk support, so their union with that support is connected.
This proves the stronger walk obstruction needed to exclude common
neighbours in the distinguished owner at the end of the LRY proof.
-/

set_option autoImplicit false
namespace HadwigerConstant.Knitting.LRY.Configuration

open scoped Classical
open Graph PartialForest
universe u v
variable {V : Type u} [Fintype V] {I : Type v} {G : SimpleGraph V} {groups : I → Finset V}
variable (C : Configuration G groups)

/-- Join every encountered component of the distinguished owner, retaining
all other owner components and all components of other owners. -/
theorem no_owner_walk (p : G.Walk C.x C.y)
    (hsmall : (p.support.toFinset \ C.forest.vertices).card <
      (Finset.univ \ C.forest.vertices).card)
    (howner : ∀ z ∈ p.support, z ∈ C.forest.vertices →
      z ∈ C.forest.ownerVertices C.left.owner) : False := by
  let P : Finset V := p.support.toFinset
  let A := (C.forest.ownerComponents C.left.owner).filter
    (fun B => (P ∩ B.tree.vertices).Nonempty)
  let U := P ∪ A.biUnion (fun B => B.tree.vertices)
  let K := P \ C.forest.vertices
  have hAsub : A ⊆ C.forest.components := by
    intro B hB
    exact (Finset.mem_filter.mp (Finset.mem_filter.mp hB).1).1
  have hAowner : ∀ B ∈ A, B.owner = C.left.owner := by
    intro B hB
    exact (Finset.mem_filter.mp (Finset.mem_filter.mp hB).1).2
  have hL : C.left ∈ A := Finset.mem_filter.mpr
    ⟨Finset.mem_filter.mpr ⟨C.left_mem, rfl⟩,
      ⟨C.x, Finset.mem_inter.mpr ⟨List.mem_toFinset.mpr p.start_mem_support, C.left.tree.contains C.x_root⟩⟩⟩
  have hR : C.right ∈ A := Finset.mem_filter.mpr
    ⟨Finset.mem_filter.mpr ⟨C.right_mem, C.same_owner.symm⟩,
      ⟨C.y, Finset.mem_inter.mpr ⟨List.mem_toFinset.mpr p.end_mem_support, C.right.tree.contains C.y_root⟩⟩⟩
  have hmany : 2 ≤ A.card := Nat.succ_le_of_lt
    (Finset.one_lt_card.mpr ⟨C.left, hL, C.right, hR, C.distinct⟩)
  have hP : (G.induce (P : Set V)).Connected := by
    have heq : (P : Set V) = {z | z ∈ p.support} := by ext z; simp [P]
    rw [heq]
    exact p.connected_induce_support
  have hconn := connected_union_attached (G := G) (P : Set V)
    (fun B : A => (B.val.tree.vertices : Set V)) hP (fun B => B.val.tree.connected)
    (by
      intro B
      obtain ⟨z, hz⟩ := (Finset.mem_filter.mp B.property).2
      exact ⟨z, (Finset.mem_inter.mp hz).1, (Finset.mem_inter.mp hz).2⟩)
  have hU : (G.induce (U : Set V)).Connected := by
    have heq : (U : Set V) = (P : Set V) ∪ {z | ∃ B : A, z ∈ (B.val.tree.vertices : Set V)} := by
      ext z
      simp only [U, Finset.mem_coe, Finset.mem_union, Finset.mem_biUnion, Set.mem_union, Set.mem_setOf_eq]
      constructor
      · rintro (hz | ⟨B, hB, hz⟩)
        · exact Or.inl hz
        · exact Or.inr ⟨⟨B, hB⟩, hz⟩
      · rintro (hz | ⟨B, hz⟩)
        · exact Or.inl hz
        · exact Or.inr ⟨B.val, B.property, hz⟩
    rw [heq]
    exact hconn
  have hroots : A.biUnion (fun B => B.roots) ⊆ U := by
    intro z hz
    obtain ⟨B, hB, hzB⟩ := Finset.mem_biUnion.mp hz
    exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨B, hB, B.tree.contains hzB⟩)
  have hsub : U ⊆ (A.biUnion fun B => B.tree.vertices) ∪ K := by
    intro z hz
    rcases Finset.mem_union.mp hz with hzP | hzA
    · by_cases hzF : z ∈ C.forest.vertices
      · obtain ⟨B, hB, hzB⟩ := Finset.mem_biUnion.mp (howner z (List.mem_toFinset.mp hzP) hzF)
        have hBA : B ∈ A := Finset.mem_filter.mpr ⟨hB, ⟨z, Finset.mem_inter.mpr ⟨hzP, hzB⟩⟩⟩
        exact Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨B, hBA, hzB⟩)
      · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hzP, hzF⟩)
    · exact Finset.mem_union_left _ hzA
  have htotal := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ C.forest.vertices)
  rw [Finset.card_univ] at htotal
  have hbudget : C.forest.order + K.card ≤ Fintype.card V - 1 := by
    change (Finset.univ \ C.forest.vertices).card + C.forest.order = Fintype.card V at htotal
    change K.card < (Finset.univ \ C.forest.vertices).card at hsmall
    omega
  exact C.minimum.no_connected_merge C.forest C.left.owner A hAsub hAowner hmany U K hU hroots hsub
    Finset.sdiff_disjoint hbudget

/-- The short form allows any old vertices of the distinguished owner. -/
theorem no_short_owner_walk (houtside : 6 ≤ (Finset.univ \ C.forest.vertices).card)
    (p : G.Walk C.x C.y) (hlen : p.length ≤ 6)
    (howner : ∀ z ∈ p.support, z ∈ C.forest.vertices →
      z ∈ C.forest.ownerVertices C.left.owner) : False := by
  let P := p.support.toFinset
  have hpair : ({C.x, C.y} : Finset V) ⊆ P ∩ C.forest.vertices := by
    intro z hz
    rcases Finset.mem_insert.mp hz with rfl | hz
    · exact Finset.mem_inter.mpr ⟨List.mem_toFinset.mpr p.start_mem_support, C.x_mem⟩
    · exact Finset.mem_singleton.mp hz ▸ Finset.mem_inter.mpr
        ⟨List.mem_toFinset.mpr p.end_mem_support, C.y_mem⟩
  have htwo := Finset.card_le_card hpair
  rw [Finset.card_pair C.x_ne_y] at htwo
  have hcard := List.toFinset_card_le (l := p.support)
  rw [SimpleGraph.Walk.length_support] at hcard
  change P.card ≤ p.length + 1 at hcard
  have hsplit := Finset.card_inter_add_card_sdiff P C.forest.vertices
  have hsmall : (P \ C.forest.vertices).card < (Finset.univ \ C.forest.vertices).card := by omega
  exact C.no_owner_walk p hsmall howner

end HadwigerConstant.Knitting.LRY.Configuration
