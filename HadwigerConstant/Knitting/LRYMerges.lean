import HadwigerConstant.Knitting.LRYBase

/-!
# Literal component merges and short outside walks in Liu--Rolek--Yu

A connected candidate joining two components is forbidden whenever its
new outside vertices still leave the partial knit proper. This gives
both the absence of old cross-component edges and the length-six walk
obstruction after the complement has at least six vertices.
-/

set_option autoImplicit false
namespace HadwigerConstant.Knitting

open scoped Classical
open PartialForest
universe u v
variable {V : Type u} [Fintype V] {I : Type v} {G : SimpleGraph V} {groups : I → Finset V}

namespace PartialForest

omit [Fintype V] in
/-- The actual minimum forbids any connected merge fitting the order budget. -/
theorem IsMinimum.no_connected_merge (F : PartialForest G groups) {bound : ℕ}
    (hF : F.IsMinimum bound) (j : I) (A : Finset (ForestPiece G groups))
    (hA : A ⊆ F.components) (howner : ∀ B ∈ A, B.owner = j) (hmany : 2 ≤ A.card)
    (U K : Finset V) (hU : (G.induce (U : Set V)).Connected)
    (hroots : A.biUnion (fun B => B.roots) ⊆ U)
    (hsub : U ⊆ (A.biUnion fun B => B.tree.vertices) ∪ K)
    (hK : Disjoint K F.vertices) (hsmall : F.order + K.card ≤ bound) : False := by
  have hR : (A.biUnion fun B => B.roots).Nonempty := by
    obtain ⟨B, hB⟩ := Finset.card_pos.mp (show 0 < A.card by omega)
    obtain ⟨r, hr⟩ := B.tree.terminal_nonempty
    exact ⟨r, Finset.mem_biUnion.mpr ⟨B, hB, hr⟩⟩
  obtain ⟨T, hT⟩ := exists_terminalTree _ U hR hroots hU
  have havoid : ∀ B ∈ F.components \ A, Disjoint T.vertices B.tree.vertices := by
    intro B hB
    obtain ⟨hBF, hBA⟩ := Finset.mem_sdiff.mp hB
    apply Finset.disjoint_left.mpr
    intro r hrT hrB
    rcases Finset.mem_union.mp (hsub (hT hrT)) with hrA | hrK
    · obtain ⟨D, hD, hrD⟩ := Finset.mem_biUnion.mp hrA
      have hne : D ≠ B := fun h => hBA (h ▸ hD)
      exact Finset.disjoint_left.mp (F.disjoint D (hA hD) B hBF hne) hrD hrB
    · exact Finset.disjoint_left.mp hK hrK (F.component_subset B hBF hrB)
  have hbound := hF.merge_bound_obstruction F j A hA howner T havoid hmany
  have hc := (Finset.card_le_card (hT.trans hsub)).trans (Finset.card_union_le _ _)
  omega

omit [Fintype V] in
/-- No graph edge joins two distinct components of one owner. -/
theorem IsMinimum.no_same_owner_edge (F : PartialForest G groups) {bound : ℕ}
    (hF : F.IsMinimum bound) (A B : ForestPiece G groups)
    (hA : A ∈ F.components) (hB : B ∈ F.components) (hne : A ≠ B) (howner : A.owner = B.owner)
    (x y : V) (hx : x ∈ A.tree.vertices) (hy : y ∈ B.tree.vertices) : ¬ G.Adj x y := by
  intro hxy
  let C : Finset (ForestPiece G groups) := {A, B}
  have hC : C ⊆ F.components := by
    intro D hD
    rcases Finset.mem_insert.mp hD with rfl | hD
    · exact hA
    · exact Finset.mem_singleton.mp hD ▸ hB
  have hcowner : ∀ D ∈ C, D.owner = A.owner := by
    intro D hD
    rcases Finset.mem_insert.mp hD with rfl | hD
    · rfl
    · exact Finset.mem_singleton.mp hD ▸ howner.symm
  have hcverts : C.biUnion (fun D => D.tree.vertices) = A.tree.vertices ∪ B.tree.vertices := by
    simp [C]
  have hconn : (G.induce ((A.tree.vertices ∪ B.tree.vertices : Finset V) : Set V)).Connected := by
    have heq : ((A.tree.vertices ∪ B.tree.vertices : Finset V) : Set V) =
        (A.tree.vertices : Set V) ∪ (B.tree.vertices : Set V) := by ext r; simp
    rw [heq]
    exact SimpleGraph.connected_induce_union
      A.tree.connected.preconnected B.tree.connected.preconnected hx hy hxy
  apply hF.no_connected_merge F A.owner C hC hcowner (by simp [C, hne])
    (A.tree.vertices ∪ B.tree.vertices) ∅ hconn
  · intro r hr
    obtain ⟨D, hD, hrD⟩ := Finset.mem_biUnion.mp hr
    rw [← hcverts]
    exact Finset.mem_biUnion.mpr ⟨D, hD, D.tree.contains hrD⟩
  · rw [hcverts, Finset.union_empty]
  · simp
  · simpa using hF.1

end PartialForest
namespace LRY.Configuration

variable (C : Configuration G groups)

lemma distinguished_nonadjacent : ¬ G.Adj C.x C.y :=
  C.minimum.no_same_owner_edge C.forest C.left C.right C.left_mem C.right_mem C.distinct
    C.same_owner C.x C.y (C.left.tree.contains C.x_root) (C.right.tree.contains C.y_root)

/-- Any outside walk that leaves one outside vertex unused gives a
forbidden proper partial-knit merge. -/
theorem no_outside_walk (p : G.Walk C.x C.y)
    (hsmall : (p.support.toFinset \ C.forest.vertices).card <
      (Finset.univ \ C.forest.vertices).card)
    (hinside : ∀ z ∈ p.support, z ∈ C.forest.vertices → z = C.x ∨ z = C.y) : False := by
  let P : Finset V := p.support.toFinset
  let K : Finset V := P \ C.forest.vertices
  let A : Finset (ForestPiece G groups) := {C.left, C.right}
  let U : Finset V := (C.left.tree.vertices ∪ P) ∪ C.right.tree.vertices
  have hPx : C.x ∈ P := List.mem_toFinset.mpr p.start_mem_support
  have hPy : C.y ∈ P := List.mem_toFinset.mpr p.end_mem_support
  have hPconn : (G.induce (P : Set V)).Connected := by
    have heq : (P : Set V) = {v | v ∈ p.support} := by ext r; simp [P]
    rw [heq]
    exact p.connected_induce_support
  have hconn₁ : (G.induce ((C.left.tree.vertices ∪ P : Finset V) : Set V)).Connected := by
    have heq : ((C.left.tree.vertices ∪ P : Finset V) : Set V) =
        (C.left.tree.vertices : Set V) ∪ (P : Set V) := by ext r; simp
    rw [heq]
    exact SimpleGraph.induce_union_connected
      C.left.tree.connected.preconnected hPconn.preconnected
      ⟨C.x, C.left.tree.contains C.x_root, hPx⟩
  have hU : (G.induce (U : Set V)).Connected := by
    have heq : (U : Set V) = ((C.left.tree.vertices ∪ P : Finset V) : Set V) ∪
        (C.right.tree.vertices : Set V) := by ext r; simp [U, or_assoc]
    rw [heq]
    exact SimpleGraph.induce_union_connected
      hconn₁.preconnected C.right.tree.connected.preconnected
      ⟨C.y, Finset.mem_union_right _ hPy, C.right.tree.contains C.y_root⟩
  have hAsub : A ⊆ C.forest.components := by
    intro D hD
    rcases Finset.mem_insert.mp hD with rfl | hD
    · exact C.left_mem
    · exact Finset.mem_singleton.mp hD ▸ C.right_mem
  have hAowner : ∀ D ∈ A, D.owner = C.left.owner := by
    intro D hD
    rcases Finset.mem_insert.mp hD with rfl | hD
    · rfl
    · exact Finset.mem_singleton.mp hD ▸ C.same_owner.symm
  have hAverts : A.biUnion (fun D => D.tree.vertices) = C.left.tree.vertices ∪ C.right.tree.vertices := by
    simp [A]
  have hroots : A.biUnion (fun D => D.roots) ⊆ U := by
    intro r hr
    obtain ⟨D, hD, hrD⟩ := Finset.mem_biUnion.mp hr
    have hv : r ∈ A.biUnion (fun D => D.tree.vertices) :=
      Finset.mem_biUnion.mpr ⟨D, hD, D.tree.contains hrD⟩
    rw [hAverts] at hv
    rcases Finset.mem_union.mp hv with hL | hR
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ hL)
    · exact Finset.mem_union_right _ hR
  have hsub : U ⊆ (A.biUnion fun D => D.tree.vertices) ∪ K := by
    rw [hAverts]
    intro r hr
    rcases Finset.mem_union.mp hr with hr | hR
    · rcases Finset.mem_union.mp hr with hL | hP
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ hL)
      · by_cases hF : r ∈ C.forest.vertices
        · rcases hinside r (List.mem_toFinset.mp hP) hF with rfl | rfl
          · exact Finset.mem_union_left _ (Finset.mem_union_left _ (C.left.tree.contains C.x_root))
          · exact Finset.mem_union_left _ (Finset.mem_union_right _ (C.right.tree.contains C.y_root))
        · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hP, hF⟩)
    · exact Finset.mem_union_left _ (Finset.mem_union_right _ hR)
  have hK : Disjoint K C.forest.vertices := Finset.sdiff_disjoint
  have htotal := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ C.forest.vertices)
  rw [Finset.card_univ] at htotal
  have hbudget : C.forest.order + K.card ≤ Fintype.card V - 1 := by
    change (Finset.univ \ C.forest.vertices).card + C.forest.order = Fintype.card V at htotal
    change K.card < (Finset.univ \ C.forest.vertices).card at hsmall
    omega
  exact C.minimum.no_connected_merge C.forest C.left.owner A hAsub hAowner
    (by simp [A, C.distinct]) U K hU hroots hsub hK hbudget

/-- A walk through the complement of length at most six would merge the
distinguished components while adding at most five outside vertices. -/
theorem no_short_outside_walk (houtside : 6 ≤ (Finset.univ \ C.forest.vertices).card)
    (p : G.Walk C.x C.y) (hlen : p.length ≤ 6)
    (hinside : ∀ z ∈ p.support, z ∈ C.forest.vertices → z = C.x ∨ z = C.y) : False := by
  let P : Finset V := p.support.toFinset
  let K : Finset V := P \ C.forest.vertices
  have hPx : C.x ∈ P := List.mem_toFinset.mpr p.start_mem_support
  have hPy : C.y ∈ P := List.mem_toFinset.mpr p.end_mem_support
  have hKsmall : K.card ≤ 5 := by
    have hpair : ({C.x, C.y} : Finset V) ⊆ P ∩ C.forest.vertices := by
      intro z hz
      rcases Finset.mem_insert.mp hz with rfl | hz
      · exact Finset.mem_inter.mpr ⟨hPx, C.x_mem⟩
      · exact Finset.mem_singleton.mp hz ▸ Finset.mem_inter.mpr ⟨hPy, C.y_mem⟩
    have htwo := Finset.card_le_card hpair
    rw [Finset.card_pair C.x_ne_y] at htwo
    have hcard := List.toFinset_card_le (l := p.support)
    rw [SimpleGraph.Walk.length_support] at hcard
    have hsplit := Finset.card_inter_add_card_sdiff P C.forest.vertices
    change (P ∩ C.forest.vertices).card + K.card = P.card at hsplit
    change P.card ≤ p.length + 1 at hcard
    omega
  exact C.no_outside_walk p (by change K.card < _; omega) hinside

/-- Joining the endpoints through an entirely outside walk is impossible
when the outside walk itself leaves some outside vertex unused. -/
theorem no_external_connector {u v : V} (hxu : G.Adj C.x u) (hyv : G.Adj C.y v)
    (p : G.Walk u v) (hout : ∀ z ∈ p.support, z ∉ C.forest.vertices)
    (hsmall : p.support.toFinset.card < (Finset.univ \ C.forest.vertices).card) : False := by
  let q : G.Walk C.x C.y := SimpleGraph.Walk.cons hxu
    (p.append (SimpleGraph.Walk.cons hyv.symm SimpleGraph.Walk.nil))
  have hsupport (z : V) : z ∈ q.support ↔ z = C.x ∨ z ∈ p.support ∨ z = C.y := by
    simp [q, SimpleGraph.Walk.support_append]
  have hsub : q.support.toFinset \ C.forest.vertices ⊆ p.support.toFinset := by
    intro z hz
    obtain ⟨hzq, hzF⟩ := Finset.mem_sdiff.mp hz
    rcases (hsupport z).mp (List.mem_toFinset.mp hzq) with rfl | hp | rfl
    · exact (hzF C.x_mem).elim
    · exact List.mem_toFinset.mpr hp
    · exact (hzF C.y_mem).elim
  apply C.no_outside_walk q ((Finset.card_le_card hsub).trans_lt hsmall)
  intro z hz hzF
  rcases (hsupport z).mp hz with rfl | hp | rfl
  · exact Or.inl rfl
  · exact (hout z hp hzF).elim
  · exact Or.inr rfl

/-- The short-walk form used for the two outside regions. -/
theorem no_short_external_connector (houtside : 6 ≤ (Finset.univ \ C.forest.vertices).card)
    {u v : V} (hxu : G.Adj C.x u) (hyv : G.Adj C.y v)
    (p : G.Walk u v) (hout : ∀ z ∈ p.support, z ∉ C.forest.vertices)
    (hlen : p.length ≤ 4) : False := by
  apply C.no_external_connector hxu hyv p hout
  have hc := List.toFinset_card_le (l := p.support)
  rw [SimpleGraph.Walk.length_support] at hc
  omega

end LRY.Configuration
end HadwigerConstant.Knitting
