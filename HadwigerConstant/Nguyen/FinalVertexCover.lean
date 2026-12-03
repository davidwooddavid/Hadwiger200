import HadwigerConstant.Nguyen.ThirdStage

/-! # Exact vertex domains and preserved template constraints at the end -/

namespace HadwigerConstant.Nguyen

open Graph Extraction
open scoped Classical
noncomputable section
universe u
variable {V : Type u} [DecidableEq V] {G : SimpleGraph V} {C : Finset ℕ}
  {U : Finset V} {k m : ℕ} {D : ChromaticContext G C U k m} {M : MaximalStage D}

namespace ChromaticContext
variable (D : ChromaticContext G C U k m)

theorem X_subset_U (i : Fin m) : D.X i ⊆ U :=
  (D.X_subset_original i).trans (colourClass_subset U D.original i)

theorem S1_subset_U : D.S1 ⊆ U := by
  intro v hv
  rcases Finset.mem_union.mp hv with hvS | hvP
  · exact D.template.precoloured_subset hvS
  · obtain ⟨i, _, hvi⟩ := Finset.mem_biUnion.mp hvP
    exact colourClass_subset U D.original i
      (D.uncoloured_subset_original i ((D.data i).removed_subset hvi))

theorem S1_residual_cover : D.S1 ∪ Finset.univ.biUnion D.X = U := by
  apply Finset.Subset.antisymm
  · intro v hv
    rcases Finset.mem_union.mp hv with hvS | hvX
    · exact D.S1_subset_U hvS
    · obtain ⟨i, _, hvi⟩ := Finset.mem_biUnion.mp hvX
      exact D.X_subset_U i hvi
  · intro v hv
    by_cases hvS : v ∈ D.template.precoloured
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ hvS)
    have hvU : v ∈ U \ D.template.precoloured := Finset.mem_sdiff.mpr ⟨hv, hvS⟩
    rw [← uncolouredClass_cover U D.template.precoloured D.original] at hvU
    obtain ⟨i, _, hvi⟩ := Finset.mem_biUnion.mp hvU
    by_cases hremoved : v ∈ (D.data i).removed
    · exact Finset.mem_union_left _ (Finset.mem_union_right _
        (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, hremoved⟩))
    · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _,
        Finset.mem_sdiff.mpr ⟨hvi, hremoved⟩⟩)

end ChromaticContext

namespace ThirdStage
variable (T : ThirdStage M)

theorem final_vertex_cover : T.S3 ∪ M.remaining.biUnion T.Y = U := by
  apply Finset.Subset.antisymm
  · intro v hv
    rcases Finset.mem_union.mp hv with hvS3 | hvY
    · rcases Finset.mem_union.mp hvS3 with hvS2 | hvP3
      · rcases Finset.mem_union.mp hvS2 with hvS1 | hvP2
        · exact D.S1_subset_U hvS1
        · obtain ⟨i, _, hvi⟩ := Finset.mem_biUnion.mp hvP2
          exact D.X_subset_U i hvi
      · obtain ⟨i, _, hvi⟩ := Finset.mem_biUnion.mp hvP3
        exact D.X_subset_U i (Finset.mem_sdiff.mp hvi).1
    · obtain ⟨i, _, hvi⟩ := Finset.mem_biUnion.mp hvY
      exact D.X_subset_U i ((D.data i).Y_subset_residual hvi)
  · intro v hv
    rw [← D.S1_residual_cover] at hv
    rcases Finset.mem_union.mp hv with hvS1 | hvX
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ hvS1))
    · obtain ⟨i, _, hvi⟩ := Finset.mem_biUnion.mp hvX
      by_cases hi : i ∈ M.selected
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _
          (Finset.mem_biUnion.mpr ⟨i, hi, hvi⟩)))
      · have hiRemaining := (M.remaining_iff i).mpr hi
        by_cases hvY : v ∈ T.Y i
        · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨i, hiRemaining, hvY⟩)
        · exact Finset.mem_union_left _ (Finset.mem_union_right _
            (Finset.mem_biUnion.mpr ⟨i, hiRemaining, Finset.mem_sdiff.mpr ⟨hvi, hvY⟩⟩))

theorem final_vertex_disjoint : Disjoint T.S3 (M.remaining.biUnion T.Y) := by
  apply Finset.disjoint_left.mpr
  intro v hvS3 hvY
  obtain ⟨i, hi, hvi⟩ := Finset.mem_biUnion.mp hvY
  have hviX := (D.data i).Y_subset_residual hvi
  rcases Finset.mem_union.mp hvS3 with hvS2 | hvP3
  · exact Finset.disjoint_left.mp (M.S2_disjoint_X i hi) hvS2 hviX
  · obtain ⟨j, _, hvj⟩ := Finset.mem_biUnion.mp hvP3
    by_cases hji : j = i
    · subst j
      exact (Finset.mem_sdiff.mp hvj).2 hvi
    · exact Finset.disjoint_left.mp (D.X_disjoint hji) (Finset.mem_sdiff.mp hvj).1 hviX

theorem original_precolours_fixed (v : V) (hv : v ∈ D.template.precoloured) :
    T.colour v = D.template.colour v := by
  have hvS1 : v ∈ D.S1 := Finset.mem_union_left _ hv
  have hvS2 : v ∈ M.S2 := Finset.mem_union_left _ hvS1
  exact (T.old_fixed v hvS2).trans
    ((M.extension.base_fixed v hvS1).trans (D.reduction.base_fixed v hv))

theorem old_forbidden_avoided (v : V) (hv : v ∈ T.S3) (hvS : v ∉ D.template.precoloured) :
    T.colour v ∉ D.template.forbidden v := by
  rcases Finset.mem_union.mp hv with hvS2 | hvP3
  · rw [T.old_fixed v hvS2]
    rcases Finset.mem_union.mp hvS2 with hvS1 | hvP2
    · change M.extension.colour v ∉ D.template.forbidden v
      rw [M.extension.base_fixed v hvS1]
      rcases Finset.mem_union.mp hvS1 with hvPre | hvP1
      · exact False.elim (hvS hvPre)
      · obtain ⟨i, _, hvi⟩ := Finset.mem_biUnion.mp hvP1
        exact D.reduction.forbidden i v hvi
    · exact M.extension.forbidden v hvP2
  · exact T.forbidden v hvP3

end ThirdStage
end
end HadwigerConstant.Nguyen
