import HadwigerConstant.Knitting.PartialForestExchange
import HadwigerConstant.Paths.Systems

/-!
# The short-connector exchange between two forest components

An actual path with all internal vertices outside the partial forest
joins two same-owner components. Pruning their union with the path gives
the paper's replacement tree. Its exact order charge proves that an
order gap of five forces every such connector to have length at least
seven.
-/

set_option autoImplicit false

namespace HadwigerConstant.Knitting.PartialForest

open scoped Classical
open Paths

universe u v
variable {V : Type u} {I : Type v} {G : SimpleGraph V} {groups : I → Finset V}

theorem connector_pruned_tree (F : PartialForest G groups)
    (A B : ForestPiece G groups) (hA : A ∈ F.components) (hB : B ∈ F.components)
    (hne : A ≠ B) (_howner : A.owner = B.owner) (p : GraphPath G)
    (hstart : p.start ∈ A.tree.vertices) (hfinish : p.finish ∈ B.tree.vertices)
    (havoid : ∀ v ∈ p.vertices, v ∈ F.vertices → v = p.start ∨ v = p.finish) :
    ∃ T : TerminalTree G (({A, B} : Finset (ForestPiece G groups)).biUnion (fun D => D.roots)),
      (∀ D ∈ F.components \ {A, B}, Disjoint T.vertices D.tree.vertices) ∧
      T.vertices.card + 1 ≤
        (({A, B} : Finset (ForestPiece G groups)).biUnion (fun D => D.tree.vertices)).card + p.length := by
  let U := A.tree.vertices ∪ B.tree.vertices
  let P := p.walk.support.toFinset
  let C := U ∪ P
  have hsP : p.start ∈ P := List.mem_toFinset.mpr p.walk.start_mem_support
  have hfP : p.finish ∈ P := List.mem_toFinset.mpr p.walk.end_mem_support
  have hsf : p.start ≠ p.finish := by
    intro h
    exact Finset.disjoint_left.mp (F.disjoint A hA B hB hne) hstart (h ▸ hfinish)
  have hconn : (G.induce (C : Set V)).Connected := by
    have hAP := SimpleGraph.induce_union_connected A.tree.connected.preconnected p.connected_vertices.preconnected
      ⟨p.start, hstart, p.start_mem⟩
    have hAPB := SimpleGraph.induce_union_connected hAP.preconnected B.tree.connected.preconnected
      ⟨p.finish, Or.inr p.finish_mem, hfinish⟩
    have heq : (C : Set V) = ((A.tree.vertices : Set V) ∪ p.vertices) ∪ (B.tree.vertices : Set V) := by
      ext v
      simp only [C, U, P, Finset.coe_union, Finset.mem_coe, List.mem_toFinset,
        GraphPath.vertices, Set.mem_union, Set.mem_setOf_eq]
      tauto
    rw [heq]
    exact hAPB
  have hroots : ({A, B} : Finset (ForestPiece G groups)).biUnion (fun D => D.roots) ⊆ C := by
    intro r hr
    obtain ⟨D, hD, hrD⟩ := Finset.mem_biUnion.mp hr
    rcases Finset.mem_insert.mp hD with hDA | hD
    · subst D
      exact Finset.mem_union_left P (Finset.mem_union_left _ (A.tree.contains hrD))
    · have heq : D = B := Finset.mem_singleton.mp hD
      subst D
      exact Finset.mem_union_left P (Finset.mem_union_right _ (B.tree.contains hrD))
  have hrnonempty : (({A, B} : Finset (ForestPiece G groups)).biUnion (fun D => D.roots)).Nonempty := by
    obtain ⟨r, hr⟩ := A.tree.terminal_nonempty
    exact ⟨r, Finset.mem_biUnion.mpr ⟨A, by simp, hr⟩⟩
  obtain ⟨T, hT⟩ := exists_terminalTree _ C hrnonempty hroots hconn
  refine ⟨T, ?_, ?_⟩
  · intro D hD
    obtain ⟨hDF, hDnot⟩ := Finset.mem_sdiff.mp hD
    have hDA : D ≠ A := fun h => hDnot (by simp [h])
    have hDB : D ≠ B := fun h => hDnot (by simp [h])
    apply Finset.disjoint_left.mpr
    intro r hrT hrD
    rcases Finset.mem_union.mp (hT hrT) with hrU | hrP
    · rcases Finset.mem_union.mp hrU with hrA | hrB
      · exact Finset.disjoint_left.mp (F.disjoint A hA D hDF hDA.symm) hrA hrD
      · exact Finset.disjoint_left.mp (F.disjoint B hB D hDF hDB.symm) hrB hrD
    · have hrpath : r ∈ p.vertices := List.mem_toFinset.mp hrP
      rcases havoid r hrpath (F.component_subset D hDF hrD) with rfl | rfl
      · exact Finset.disjoint_left.mp (F.disjoint A hA D hDF hDA.symm) hstart hrD
      · exact Finset.disjoint_left.mp (F.disjoint B hB D hDF hDB.symm) hfinish hrD
  · have hPcard : P.card = p.length + 1 := by
      rw [List.toFinset_card_of_nodup p.simple.support_nodup]
      exact p.walk.length_support
    have hint : 2 ≤ (U ∩ P).card := by
      have hsub : ({p.start, p.finish} : Finset V) ⊆ U ∩ P := by
        intro r hr
        rcases Finset.mem_insert.mp hr with rfl | hr
        · exact Finset.mem_inter.mpr ⟨Finset.mem_union_left _ hstart, hsP⟩
        · have heq : r = p.finish := Finset.mem_singleton.mp hr
          subst r
          exact Finset.mem_inter.mpr ⟨Finset.mem_union_right _ hfinish, hfP⟩
      have hc := Finset.card_le_card hsub
      simpa [hsf] using hc
    have hcard := Finset.card_union_add_card_inter U P
    have hsmall := Finset.card_le_card hT
    have hactive : (({A, B} : Finset (ForestPiece G groups)).biUnion (fun D => D.tree.vertices)) = U := by
      simp [U]
    rw [hactive]
    change T.vertices.card ≤ (U ∪ P).card at hsmall
    omega

theorem IsMinimum.connector_length_bound (F : PartialForest G groups) {bound : ℕ}
    (hF : F.IsMinimum bound) (A B : ForestPiece G groups)
    (hA : A ∈ F.components) (hB : B ∈ F.components) (hne : A ≠ B)
    (howner : A.owner = B.owner) (p : GraphPath G)
    (hstart : p.start ∈ A.tree.vertices) (hfinish : p.finish ∈ B.tree.vertices)
    (havoid : ∀ v ∈ p.vertices, v ∈ F.vertices → v = p.start ∨ v = p.finish) :
    bound + 2 ≤ F.order + p.length := by
  obtain ⟨T, hT, hcard⟩ := F.connector_pruned_tree A B hA hB hne howner p hstart hfinish havoid
  have hsub : ({A, B} : Finset (ForestPiece G groups)) ⊆ F.components := by
    intro D hD
    rcases Finset.mem_insert.mp hD with rfl | hD
    · exact hA
    · exact Finset.mem_singleton.mp hD ▸ hB
  have ho : ∀ D ∈ ({A, B} : Finset (ForestPiece G groups)), D.owner = A.owner := by
    intro D hD
    rcases Finset.mem_insert.mp hD with rfl | hD
    · rfl
    · exact (Finset.mem_singleton.mp hD) ▸ howner.symm
  have htwo : 2 ≤ ({A, B} : Finset (ForestPiece G groups)).card := by simp [hne]
  have hbudget := hF.merge_bound_obstruction F A.owner {A, B} hsub ho T hT htwo
  omega

theorem IsMinimum.connector_length_seven (F : PartialForest G groups) {bound : ℕ}
    (hF : F.IsMinimum bound) (hgap : F.order + 5 ≤ bound)
    (A B : ForestPiece G groups) (hA : A ∈ F.components) (hB : B ∈ F.components)
    (hne : A ≠ B) (howner : A.owner = B.owner) (p : GraphPath G)
    (hstart : p.start ∈ A.tree.vertices) (hfinish : p.finish ∈ B.tree.vertices)
    (havoid : ∀ v ∈ p.vertices, v ∈ F.vertices → v = p.start ∨ v = p.finish) : 7 ≤ p.length := by
  have h := hF.connector_length_bound F A B hA hB hne howner p hstart hfinish havoid
  omega

assert_no_sorry connector_pruned_tree
assert_no_sorry IsMinimum.connector_length_seven
#print axioms IsMinimum.connector_length_seven

end HadwigerConstant.Knitting.PartialForest
