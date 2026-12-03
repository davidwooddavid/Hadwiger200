import HadwigerConstant.ReedSeymour.Touching

/-!
# Replacing actual parts by a partition of their union

The two Reed--Seymour refinements replace either one old part or two old
parts. This finite construction leaves every other part unchanged and
inserts a literal partition of exactly the removed vertices.
-/

set_option autoImplicit false
namespace HadwigerConstant.ReedSeymour
open scoped Classical
universe u
variable {V : Type u} [Fintype V] [DecidableEq V]

theorem old_part_disjoint_removed (P : VertexPartition V) (D : Finset (Finset V))
    (hD : D ⊆ P.parts) {X : Finset V} (hX : X ∈ P.parts \ D) :
    Disjoint X (D.biUnion id) := by
  apply Finset.disjoint_left.mpr
  intro v hvX hvD
  obtain ⟨Y, hY, hvY⟩ := Finset.mem_biUnion.mp hvD
  have he := P.eq_of_mem_parts (Finset.mem_sdiff.mp hX).1 (hD hY) hvX hvY
  exact (Finset.mem_sdiff.mp hX).2 (he.symm ▸ hY)

noncomputable def splicePartition (P : VertexPartition V) (D : Finset (Finset V))
    (hD : D ⊆ P.parts) (Q : Finpartition (D.biUnion id)) : VertexPartition V :=
  Finpartition.ofExistsUnique ((P.parts \ D) ∪ Q.parts)
    (fun _ _ => Finset.subset_univ _)
    (by
      intro v _
      by_cases hvD : v ∈ D.biUnion id
      · obtain ⟨Y, ⟨hY, hvY⟩, huniq⟩ := Q.existsUnique_mem hvD
        refine ⟨Y, ⟨Finset.mem_union_right _ hY, hvY⟩, ?_⟩
        intro Z hZ
        rcases Finset.mem_union.mp hZ.1 with hZold | hZnew
        · exact (Finset.disjoint_left.mp (old_part_disjoint_removed P D hD hZold) hZ.2 hvD).elim
        · exact huniq Z ⟨hZnew, hZ.2⟩
      · obtain ⟨X, hX, hvX⟩ := P.exists_mem (Finset.mem_univ v)
        have hXD : X ∉ D := by
          intro h
          exact hvD (Finset.mem_biUnion.mpr ⟨X, h, hvX⟩)
        refine ⟨X, ⟨Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hX, hXD⟩), hvX⟩, ?_⟩
        intro Z hZ
        rcases Finset.mem_union.mp hZ.1 with hZold | hZnew
        · exact P.eq_of_mem_parts (Finset.mem_sdiff.mp hZold).1 hX hZ.2 hvX
        · exact (hvD (Q.subset hZnew hZ.2)).elim)
    (by
      intro h
      rcases Finset.mem_union.mp h with hOld | hNew
      · exact P.empty_notMem_parts (Finset.mem_sdiff.mp hOld).1
      · exact Q.empty_notMem_parts hNew)

theorem splicePartition_parts (P : VertexPartition V) (D : Finset (Finset V))
    (hD : D ⊆ P.parts) (Q : Finpartition (D.biUnion id)) :
    (splicePartition P D hD Q).parts = (P.parts \ D) ∪ Q.parts := rfl

end HadwigerConstant.ReedSeymour
