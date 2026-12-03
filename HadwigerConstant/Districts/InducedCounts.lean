import HadwigerConstant.Graph.IncidentDecomposition
import HadwigerConstant.Graph.ClosedNeighbourhood
import Mathlib.Data.Nat.Choose.Cast

/-!
# Literal induced-edge counts for Mader extraction

The minimum-order argument uses vertex deletion and small separations.
These helpers count the actual ambient edge sets, including the exact
loss of one vertex and the covering of edges by the two induced sides.
-/

set_option autoImplicit false
namespace HadwigerConstant.Districts.Mader

open Graph
open scoped Classical
universe u
variable {V : Type u} [Fintype V] [DecidableEq V] {G : SimpleGraph V}

omit [Fintype V] [DecidableEq V] in
lemma card_induced_finset (S : Finset V) : Fintype.card (S : Set V) = S.card := by
  rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq, Set.ncard_coe_finset]

omit [DecidableEq V] in
lemma edgeCount_le_complete (G : SimpleGraph V) :
    (edgeCount G : ℝ) ≤ (Fintype.card V : ℝ) * (Fintype.card V - 1) / 2 := by
  have h : (edgeCount G : ℝ) ≤ ((Fintype.card V).choose 2 : ℝ) := by
    exact_mod_cast G.card_edgeFinset_le_card_choose_two
  simpa only [Nat.cast_choose_two] using h

lemma insideEdges_le_complete (S : Finset V) :
    ((insideEdges G S).card : ℝ) ≤ (S.card : ℝ) * (S.card - 1) / 2 := by
  rw [insideEdges_card]
  simpa only [card_induced_finset] using edgeCount_le_complete (G.induce (S : Set V))

/-- Mapping an induced internal-edge set keeps precisely its original endpoints. -/
lemma map_insideEdges_induce (A : Finset V) (S : Finset (A : Set V)) :
    (insideEdges (G.induce (A : Set V)) S).map
      (Function.Embedding.subtype (fun v => v ∈ (A : Set V))).sym2Map =
        insideEdges G (S.image Subtype.val) := by
  apply Finset.Subset.antisymm
  · intro e he
    obtain ⟨e', he', rfl⟩ := Finset.mem_map.mp he
    rcases e' with ⟨⟨x, y⟩⟩
    obtain ⟨hxy, hx, hy⟩ := (mem_insideEdges_pair _ _ _ _).mp he'
    exact (mem_insideEdges_pair _ _ _ _).mpr ⟨hxy,
      Finset.mem_image.mpr ⟨x, hx, rfl⟩, Finset.mem_image.mpr ⟨y, hy, rfl⟩⟩
  · rintro ⟨⟨x, y⟩⟩ he
    obtain ⟨hxy, hx, hy⟩ := (mem_insideEdges_pair _ _ _ _).mp he
    obtain ⟨x', hx', rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨y', hy', rfl⟩ := Finset.mem_image.mp hy
    exact Finset.mem_map.mpr ⟨s(x', y'), (mem_insideEdges_pair _ _ _ _).mpr ⟨hxy, hx', hy'⟩, rfl⟩

lemma insideEdges_induce_image_card (A : Finset V) (S : Finset (A : Set V)) :
    (insideEdges (G.induce (A : Set V)) S).card = (insideEdges G (S.image Subtype.val)).card := by
  have h := congrArg Finset.card (map_insideEdges_induce (G := G) A S)
  simpa only [Finset.card_map] using h

/-- Deleting the actual vertex loses exactly its degree in the induced graph. -/
lemma insideEdges_vertex_deletion (S : Finset V) (v : (S : Set V)) :
    (insideEdges G (S.erase v.val)).card + (G.induce (S : Set V)).degree v = (insideEdges G S).card := by
  let E := incidentEdges G {v.val} ∩ insideEdges G S
  have hpart : insideEdges G S = insideEdges G (S.erase v.val) ∪ E := by
    ext ⟨⟨x, y⟩⟩
    simp only [mem_insideEdges_pair, Finset.mem_union, E, Finset.mem_inter,
      mem_incidentEdges_pair, Finset.mem_singleton, Finset.mem_erase]
    tauto
  have hdisj : Disjoint (insideEdges G (S.erase v.val)) E := by
    apply Finset.disjoint_left.mpr
    rintro ⟨⟨x, y⟩⟩ h₁ h₂
    obtain ⟨_, hx, hy⟩ := (mem_insideEdges_pair _ _ _ _).mp h₁
    have hxy := (mem_incidentEdges_pair _ _ _ _).mp (Finset.mem_inter.mp h₂).1
    rcases hxy.2 with hxv | hyv
    · exact (Finset.mem_erase.mp hx).1 (Finset.mem_singleton.mp hxv)
    · exact (Finset.mem_erase.mp hy).1 (Finset.mem_singleton.mp hyv)
  have hmap := congrArg Finset.card (map_incidentEdges_induce G S ({v} : Finset (S : Set V)))
  have hE : (G.induce (S : Set V)).degree v = E.card := by
    rw [Finset.card_map, Finset.image_singleton] at hmap
    change rho (G.induce (S : Set V)) {v} = E.card at hmap
    rwa [rho_singleton] at hmap
  have hc := congrArg Finset.card hpart
  rw [Finset.card_union_of_disjoint hdisj, ← hE] at hc
  omega

lemma separation_edge_same_side (T : Separation G) {x y : V} (hxy : G.Adj x y) :
    (x ∈ T.left ∧ y ∈ T.left) ∨ (x ∈ T.right ∧ y ∈ T.right) := by
  by_cases hx : x ∈ T.left
  · by_cases hy : y ∈ T.left
    · exact Or.inl ⟨hx, hy⟩
    · have hyR := (T.mem_left_or_right y).resolve_left hy
      have hxR : x ∈ T.right := by
        by_contra hn
        exact T.no_cross x hx hn y hyR hy hxy
      exact Or.inr ⟨hxR, hyR⟩
  · have hxR := (T.mem_left_or_right x).resolve_left hx
    by_cases hyR : y ∈ T.right
    · exact Or.inr ⟨hxR, hyR⟩
    · have hy := (T.mem_left_or_right y).resolve_right hyR
      exact (T.no_cross y hy hyR x hxR hx hxy.symm).elim

lemma separation_edgeCount_le (T : Separation G) :
    edgeCount G ≤ (insideEdges G T.left).card + (insideEdges G T.right).card := by
  have hsub : G.edgeFinset ⊆ insideEdges G T.left ∪ insideEdges G T.right := by
    rintro ⟨⟨x, y⟩⟩ h
    have hxy := G.mem_edgeFinset.mp h
    rcases separation_edge_same_side T hxy with ⟨hx, hy⟩ | ⟨hx, hy⟩
    · exact Finset.mem_union_left _ ((mem_insideEdges_pair _ _ _ _).mpr ⟨hxy, hx, hy⟩)
    · exact Finset.mem_union_right _ ((mem_insideEdges_pair _ _ _ _).mpr ⟨hxy, hx, hy⟩)
  exact (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)

/-- A far vertex has fewer neighbours than vertices on its own side. -/
lemma separation_degree_lt_right (T : Separation G) {x : V} (hx : x ∈ T.right \ T.left) :
    G.degree x < T.right.card := by
  have hsub : G.neighborFinset x ⊆ T.right.erase x := by
    intro y hy
    have hxy := (G.mem_neighborFinset x y).mp hy
    have hyR := T.neighbour_mem_right G hx hxy
    exact Finset.mem_erase.mpr ⟨hxy.ne.symm, hyR⟩
  have hc := Finset.card_le_card hsub
  rw [SimpleGraph.card_neighborFinset_eq_degree] at hc
  have hcard := Finset.card_erase_add_one (Finset.mem_sdiff.mp hx).1
  omega

end HadwigerConstant.Districts.Mader
