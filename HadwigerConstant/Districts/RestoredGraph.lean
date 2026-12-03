import HadwigerConstant.Districts.AccountingSteps
import HadwigerConstant.Districts.OriginalSetOperations
import HadwigerConstant.Deletion.CrossCounts

/-!
# The restored bipartite minor for crowded deletions

Restoring every deleted original vertex while retaining exactly the
contracted blocks produces an actual minor of the initial graph. The
bipartite edge count is exactly the original-name block incidence sum.
-/

set_option autoImplicit false
namespace HadwigerConstant.Districts.Weighted
open Graph
open scoped Classical
universe u
variable {V : Type u} [Fintype V] {G : SimpleGraph V} {a t Q : ℝ} {S : State G}

namespace Accounting
variable (C : Accounting a t Q S)

noncomputable def restored : State G where
  originals := S.originals ∪ (C.Y ∪ C.Z)
  blocks := S.blocks
  connected := S.connected
  disjoint := S.disjoint
  avoids := by
    intro A hA
    apply Finset.disjoint_union_right.mpr
    refine ⟨S.avoids A hA, ?_⟩
    apply Finset.disjoint_left.mpr
    intro v hvA hvD
    exact Finset.disjoint_left.mp C.partition.avoids_blocks hvD
      ((S.mem_blockVertices v).mpr ⟨A, hA, hvA⟩)

lemma Y_subset_restored : C.Y ⊆ C.restored.originals := by
  intro v hv
  exact Finset.mem_union_right _ (Finset.mem_union_left _ hv)

lemma restored_parts_disjoint : Disjoint C.restored.contractedSet (C.restored.originalSet C.Y) := by
  apply Finset.disjoint_left.mpr
  intro x hx hY
  cases x with
  | inl A => exact C.restored.inl_not_mem_originalSet C.Y A hY
  | inr v => exact C.restored.inr_not_mem_contractedSet v hx

lemma restored_original_neighbor_count (y : C.Y) :
    (C.restored.contractedSet.filter (fun x => C.restored.graph.Adj
      (Sum.inr ⟨y.val, C.Y_subset_restored y.property⟩) x)).card =
        (blockNeighbors (G := G) S.blocks y.val).card := by
  let v : C.restored.originals := ⟨y.val, C.Y_subset_restored y.property⟩
  have heq : C.restored.contractedSet.filter (fun x => C.restored.graph.Adj (Sum.inr v) x) =
      (contractedNeighbors C.restored v).image Sum.inl := by
    ext x
    cases x with
    | inl A => simp [State.contractedSet, contractedNeighbors]
    | inr w => simp [State.contractedSet]
  rw [heq, Finset.card_image_of_injective _ Sum.inl_injective]
  exact C.restored.contractedNeighbors_original_count v

lemma restored_cross_count :
    Deletion.crossEdges C.restored.graph C.restored.contractedSet (C.restored.originalSet C.Y) =
      blockIncidence (G := G) S.blocks C.Y := by
  rw [Deletion.crossEdges_comm, Deletion.crossEdges_eq_sum C.restored.graph
    (C.restored.originalSet C.Y) C.restored.contractedSet C.restored_parts_disjoint.symm]
  rw [← Finset.sum_coe_sort]
  unfold blockIncidence
  have hr : (∑ y ∈ C.Y, (blockNeighbors (G := G) S.blocks y).card) =
      ∑ y : C.Y, (blockNeighbors (G := G) S.blocks y.val).card :=
    (Finset.sum_coe_sort C.Y _).symm
  rw [hr]
  apply Fintype.sum_equiv (C.restored.originalSetEquiv C.Y C.Y_subset_restored)
  intro q
  rcases q with ⟨q, hq⟩
  cases q with
  | inl A => exact (C.restored.inl_not_mem_originalSet C.Y A hq).elim
  | inr v =>
    have hvY := (C.restored.inr_mem_originalSet C.Y v).mp hq
    exact C.restored_original_neighbor_count ⟨v.val, hvY⟩

/-- The exact Norin--Postle application is to an actual bipartite
subgraph of the restored minor, with the actual final block incidences. -/
theorem incidence_bound (hNP : Deletion.NorinPostleStatement.{u}) (t : ℕ) (ht : 3 ≤ t)
    (hno : ¬ HasCliqueMinor G t) :
    (blockIncidence (G := G) S.blocks C.Y : ℝ) ≤
      6400 * (t : ℝ) * Real.sqrt (Real.log t) * Real.sqrt ((S.blocks.card : ℝ) * C.Y.card) +
        ((t : ℝ) - 2) * (S.blocks.card + C.Y.card) := by
  let H := C.restored.graph.between (C.restored.contractedSet : Set C.restored.Vertex)
    (C.restored.originalSet C.Y : Set C.restored.Vertex)
  have hnoR := C.restored.noCliqueMinor hno
  have hnoH : ¬ HasCliqueMinor H t := fun hm =>
    hnoR ((MinorModel.ofInjectiveHom
      ({ toFun := id, map_rel' := fun h => C.restored.graph.between_le h } : H →g C.restored.graph)
      Function.injective_id).hasCliqueMinor hm)
  have hd : Disjoint (C.restored.contractedSet : Set C.restored.Vertex)
      (C.restored.originalSet C.Y : Set C.restored.Vertex) := by simpa using C.restored_parts_disjoint
  have hbound := hNP C.restored.Vertex H t ht hnoH C.restored.contractedSet
    (C.restored.originalSet C.Y) (C.restored.graph.between_isBipartiteWith hd)
  change (Deletion.crossEdges C.restored.graph C.restored.contractedSet (C.restored.originalSet C.Y) : ℝ) ≤ _ at hbound
  rw [C.restored_cross_count, C.restored.contractedSet_card,
    C.restored.originalSet_card C.Y C.Y_subset_restored] at hbound
  exact hbound

end Accounting
end HadwigerConstant.Districts.Weighted
