import HadwigerConstant.Knitting.LRYReplacement
import HadwigerConstant.Knitting.LRYMerges

/-!
# Nonempty endpoint neighbourhoods in Liu--Rolek--Yu

The degree contradiction in Lemma 3 counts actual non-neighbours in the
owner supports. Each owner with an extra neighbour of an outside vertex
supplies an exchanged non-neighbour of the endpoint. The disconnected
distinguished owner supplies the two additional non-neighbours given by
the endpoint itself and the other distinguished terminal.
-/

set_option autoImplicit false
namespace HadwigerConstant.Knitting.LRY

open scoped Classical
open PartialForest
universe u v
variable {V : Type u} [Fintype V] {I : Type v} [Fintype I]
  {G : SimpleGraph V} {groups : I → Finset V}

namespace Configuration
variable (C : Configuration G groups)

omit [Fintype I] in
lemma left_mem_owner : C.x ∈ C.forest.ownerVertices C.left.owner :=
  Finset.mem_biUnion.mpr ⟨C.left, Finset.mem_filter.mpr ⟨C.left_mem, rfl⟩,
    C.left.tree.contains C.x_root⟩

omit [Fintype I] in
lemma right_mem_owner : C.y ∈ C.forest.ownerVertices C.left.owner :=
  Finset.mem_biUnion.mpr ⟨C.right, Finset.mem_filter.mpr ⟨C.right_mem, C.same_owner.symm⟩,
    C.right.tree.contains C.y_root⟩

/-- The common counting argument for an empty first neighbourhood. The
exchange hypothesis records an actual non-neighbour in each excess owner. -/
theorem empty_first_degree_obstruction (k : ℕ) (hk : ∑ i, (groups i).card = k)
    (hdegree : ∀ v, Fintype.card V + k ≤ 2 * G.degree v + 2)
    (z w : V) (hz : z ∈ C.forest.ownerVertices C.left.owner)
    (hw : w ∈ C.forest.ownerVertices C.left.owner) (hzw : z ≠ w) (hnadj : ¬ G.Adj z w)
    (hempty : C.first z = ∅) (u : V) (hu : u ∉ C.forest.vertices)
    (hexchange : ∀ j, (groups j).card + 1 ≤ (G.neighborFinset u ∩ C.forest.ownerVertices j).card →
      ∃ v ∈ C.forest.ownerVertices j, ¬ G.Adj z v) : False := by
  let d : I → ℕ := fun j => (G.neighborFinset u ∩ C.forest.ownerVertices j).card
  let e : I → ℕ := fun j => (C.forest.ownerVertices j \ G.neighborFinset z).card
  have he₀ : 2 ≤ e C.left.owner := by
    have hpair : ({z, w} : Finset V) ⊆ C.forest.ownerVertices C.left.owner \ G.neighborFinset z := by
      intro a ha
      rcases Finset.mem_insert.mp ha with rfl | ha
      · exact Finset.mem_sdiff.mpr ⟨hz, by simpa only [SimpleGraph.mem_neighborFinset] using G.loopless.irrefl _⟩
      · rw [Finset.mem_singleton.mp ha]
        exact Finset.mem_sdiff.mpr ⟨hw, by simpa only [SimpleGraph.mem_neighborFinset] using hnadj⟩
    have hc := Finset.card_le_card hpair
    rwa [Finset.card_pair hzw] at hc
  have hd₀ : d C.left.owner ≤ (groups C.left.owner).card := by
    have hd := C.minimum.owner_neighbor_bound C.forest C.left.owner u hu
    have hcomp := C.distinguished_owner_components
    have hn : ¬ ((C.forest.ownerComponents C.left.owner).card = 1 ∧
      2 ≤ (groups C.left.owner).card) := by omega
    simpa only [if_neg hn, add_zero] using hd
  have heach (j : I) : d j + (if j = C.left.owner then 2 else 0) ≤ (groups j).card + e j := by
    by_cases hj : j = C.left.owner
    · subst j
      simp only [↓reduceIte]
      omega
    · rw [if_neg hj, add_zero]
      by_cases hd : d j ≤ (groups j).card
      · omega
      · have hex := hexchange j (by change (groups j).card + 1 ≤ d j; omega)
        obtain ⟨v, hv, hn⟩ := hex
        have he : 1 ≤ e j := Finset.card_pos.mpr
          ⟨v, Finset.mem_sdiff.mpr ⟨hv, by simpa only [SimpleGraph.mem_neighborFinset] using hn⟩⟩
        have hbound := C.minimum.owner_neighbor_bound C.forest j u hu
        have hbonus : (if (C.forest.ownerComponents j).card = 1 ∧ 2 ≤ (groups j).card then 1 else 0) ≤ 1 := by
          split_ifs <;> omega
        change d j ≤ (groups j).card + _ at hbound
        omega
  have hsum := Finset.sum_le_sum (s := Finset.univ) (fun j _ => heach j)
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib] at hsum
  have hflag : (∑ j : I, if j = C.left.owner then 2 else 0) = 2 := by simp
  rw [hflag, hk] at hsum
  have horder : C.forest.order = ∑ j, (C.forest.ownerVertices j).card := by
    rw [PartialForest.order, C.forest.vertices_eq_owner_union]
    exact Finset.card_biUnion (fun i _ j _ hij => C.forest.owner_vertices_disjoint hij)
  have hsplit : (∑ j, (G.neighborFinset z ∩ C.forest.ownerVertices j).card) + ∑ j, e j = C.forest.order := by
    rw [horder, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    simpa only [e, Finset.inter_comm] using
      Finset.card_inter_add_card_sdiff (C.forest.ownerVertices j) (G.neighborFinset z)
  have hzsub : G.neighborFinset z ⊆ C.forest.vertices := by
    intro a ha
    by_contra hn
    have hmem := (C.mem_first z a).mpr ⟨(G.mem_neighborFinset z a).mp ha, hn⟩
    rw [hempty] at hmem
    exact Finset.notMem_empty _ hmem
  have hzdegree : (G.neighborFinset z ∩ C.forest.vertices).card = G.degree z := by
    rw [Finset.inter_eq_left.mpr hzsub, SimpleGraph.card_neighborFinset_eq_degree]
  rw [← C.forest.neighbor_count_eq_sum z, hzdegree] at hsplit
  have hdu : ∑ j, d j = (G.neighborFinset u ∩ C.forest.vertices).card :=
    (C.forest.neighbor_count_eq_sum u).symm
  rw [hdu] at hsum
  have houtside : (G.neighborFinset u \ C.forest.vertices).card + 1 ≤
      (Finset.univ \ C.forest.vertices).card := by
    have hsub : G.neighborFinset u \ C.forest.vertices ⊆ (Finset.univ \ C.forest.vertices).erase u := by
      intro a ha
      obtain ⟨haN, haF⟩ := Finset.mem_sdiff.mp ha
      have hua := (G.mem_neighborFinset u a).mp haN
      exact Finset.mem_erase.mpr ⟨hua.ne.symm, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, haF⟩⟩
    have hc := Finset.card_le_card hsub
    have hcount := Finset.card_erase_add_one (Finset.mem_sdiff.mpr ⟨Finset.mem_univ u, hu⟩)
    omega
  have htotal := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ C.forest.vertices)
  rw [Finset.card_univ] at htotal
  change (Finset.univ \ C.forest.vertices).card + C.forest.order = Fintype.card V at htotal
  have hdupart := C.degree_decomposition u
  have hd₁ := hdegree z
  have hd₂ := hdegree u
  omega

end Configuration
namespace IsExtremal

variable {C : Configuration G groups} (hC : IsExtremal C)
include hC

/-- The left outside neighbourhood is nonempty, as in Lemma 3 of the primary proof. -/
theorem first_left_nonempty (k : ℕ) (hk : ∑ i, (groups i).card = k)
    (hn : 0 < Fintype.card V)
    (hdegree : ∀ v, Fintype.card V + k ≤ 2 * G.degree v + 2) :
    (C.first C.x).Nonempty := by
  by_contra hnA
  have hempty := Finset.not_nonempty_iff_eq_empty.mp hnA
  obtain ⟨u, hu⟩ := C.outside_nonempty hn
  have huF := (Finset.mem_sdiff.mp hu).2
  apply C.empty_first_degree_obstruction k hk hdegree C.x C.y C.left_mem_owner C.right_mem_owner
    C.x_ne_y C.distinguished_nonadjacent hempty u huF
  intro j hmany
  obtain ⟨D, v, hv, hx, _, hverts⟩ := C.eligible_exchange j u huF
    (G.neighborFinset u ∩ C.forest.ownerVertices j) (Finset.Subset.refl _) hmany
  refine ⟨v, (Finset.mem_inter.mp hv).2, ?_⟩
  intro h_adj
  have hvout : v ∉ D.forest.vertices := by rw [hverts]; exact Finset.notMem_erase _ _
  have hD : (D.first D.x).Nonempty := ⟨v, (D.mem_first D.x v).mpr ⟨by rwa [hx], hvout⟩⟩
  exact hnA (hC.first_left_priority D hD)

/-- The right outside neighbourhood is nonempty. An old left neighbour
different from the exchanged outside vertex retains the first priority. -/
theorem first_right_nonempty (k : ℕ) (hk : ∑ i, (groups i).card = k)
    (hn : 2 * k + 3 ≤ Fintype.card V)
    (hdegree : ∀ v, Fintype.card V + k ≤ 2 * G.degree v + 2) :
    (C.first C.y).Nonempty := by
  obtain ⟨a, ha⟩ := hC.first_left_nonempty k hk (by omega) hdegree
  have haF := (C.mem_first C.x a).mp ha
  have hout := C.outside_size_at_least_three k hk hn hdegree
  have hex : ∃ u ∈ Finset.univ \ C.forest.vertices, u ≠ a := by
    by_contra h
    have hs : Finset.univ \ C.forest.vertices ⊆ {a} := by
      intro u hu
      apply Finset.mem_singleton.mpr
      by_contra hne
      exact h ⟨u, hu, hne⟩
    have hc := Finset.card_le_card hs
    simp only [Finset.card_singleton] at hc
    omega
  obtain ⟨u, hu, hua⟩ := hex
  have huF := (Finset.mem_sdiff.mp hu).2
  by_contra hnB
  have hempty := Finset.not_nonempty_iff_eq_empty.mp hnB
  apply C.empty_first_degree_obstruction k hk hdegree C.y C.x C.right_mem_owner C.left_mem_owner
    C.x_ne_y.symm (fun h => C.distinguished_nonadjacent h.symm) hempty u huF
  intro j hmany
  obtain ⟨D, v, hv, hx, hy, hverts⟩ := C.eligible_exchange j u huF
    (G.neighborFinset u ∩ C.forest.ownerVertices j) (Finset.Subset.refl _) hmany
  refine ⟨v, (Finset.mem_inter.mp hv).2, ?_⟩
  intro h_adj
  have hvout : v ∉ D.forest.vertices := by rw [hverts]; exact Finset.notMem_erase _ _
  have hDy : (D.first D.y).Nonempty := ⟨v, (D.mem_first D.y v).mpr ⟨by rwa [hy], hvout⟩⟩
  have haout : a ∉ D.forest.vertices := by
    intro ham
    rw [hverts] at ham
    rcases Finset.mem_insert.mp (Finset.mem_of_mem_erase ham) with hau | haold
    · exact hua hau.symm
    · exact haF.2 haold
  have hDx : (D.first D.x).Nonempty := ⟨a, (D.mem_first D.x a).mpr ⟨by rw [hx]; exact haF.1, haout⟩⟩
  exact hnB (hC.first_right_priority D hDx hDy)

end IsExtremal
end HadwigerConstant.Knitting.LRY
