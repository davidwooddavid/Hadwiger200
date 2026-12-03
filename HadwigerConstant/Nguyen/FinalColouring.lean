import HadwigerConstant.Nguyen.FinalVertexCover
import HadwigerConstant.Nguyen.FinalPaletteApplication

/-! # Finishing Nguyen Lemma4.1 on the actual template and graph -/

namespace HadwigerConstant.Nguyen

open Graph Extraction
open scoped Classical
noncomputable section
universe u
variable {V : Type u} [DecidableEq V] {G : SimpleGraph V} {C : Finset ℕ}
  {U : Finset V} {k m : ℕ} {D : ChromaticContext G C U k m} {M : MaximalStage D}

namespace ThirdStage
variable (T : ThirdStage M)

/-- Actual representatives of all final minimum parts extend the
literal third-stage colouring to a colouring respecting the original
template on every vertex of U. -/
theorem respects_of_final_representatives (f : ↥M.remaining → ℕ)
    (hf : Function.Injective f) (hfL : ∀ i, f i ∈ T.L i.val) :
    ∃ g : V → ℕ, D.template.Respects g := by
  let Q : ↥M.remaining → Finset V := fun i => T.Y i.val
  have hQsub (i : ↥M.remaining) : Q i ⊆ D.originalClass i.val :=
    ((D.data i.val).Y_subset_residual).trans (D.X_subset_original i.val)
  have hQ : Pairwise fun i j : ↥M.remaining => Disjoint (Q i) (Q j) := by
    intro i j hij
    exact (D.original_disjoint (fun h => hij (Subtype.ext h))).mono (hQsub i) (hQsub j)
  have hcover : Finset.univ.biUnion Q = M.remaining.biUnion T.Y := by
    ext v
    constructor
    · intro hv
      obtain ⟨i, _, hvi⟩ := Finset.mem_biUnion.mp hv
      exact Finset.mem_biUnion.mpr ⟨i.val, i.property, hvi⟩
    · intro hv
      obtain ⟨i, hi, hvi⟩ := Finset.mem_biUnion.mp hv
      exact Finset.mem_biUnion.mpr ⟨⟨i, hi⟩, Finset.mem_univ _, hvi⟩
  have hIndependent (i : ↥M.remaining) (_ : i ∈ Finset.univ) :
      G.IsIndepSet ((Q i : Finset V) : Set V) := by
    apply G.isIndepSet_iff.mpr
    intro v hv w hw hne
    exact G.isIndepSet_iff.mp (D.original_independent i.val) (hQsub i hv) (hQsub i hw) hne
  have hpalette (i : ↥M.remaining) (_ : i ∈ Finset.univ) : f i ∈ C :=
    (Finset.mem_sdiff.mp (allowedPalette_mem (hfL i)).1).1
  have hsafe (i : ↥M.remaining) (_ : i ∈ Finset.univ)
      (v : V) (hv : v ∈ Q i) (w : V) (hw : w ∈ T.S3)
      (hAdj : G.Adj v w) : f i ≠ T.colour w := by
    by_cases hwClass : w ∈ D.originalClass i.val
    · exact fun _ => G.isIndepSet_iff.mp (D.original_independent i.val)
        (hQsub i hv) hwClass hAdj.ne hAdj
    · intro heq
      have hnot := (Finset.mem_sdiff.mp (allowedPalette_mem (hfL i)).1).2
      exact hnot (Finset.mem_image.mpr ⟨w, Finset.mem_sdiff.mpr ⟨hw, hwClass⟩, heq.symm⟩)
  obtain ⟨hproper, hold⟩ := paintParts_distinct_partial G C T.S3 Finset.univ Q f T.colour hQ
    (by simpa only [hcover] using T.final_vertex_disjoint)
    hIndependent (fun _ _ _ _ heq => hf heq) T.proper hpalette hsafe
  let g := paintParts Finset.univ Q f T.colour
  have hdom : T.S3 ∪ Finset.univ.biUnion Q = U := by rw [hcover, T.final_vertex_cover]
  rw [hdom] at hproper
  refine ⟨g, hproper, ?_, ?_⟩
  · intro v hv
    have hvS3 : v ∈ T.S3 := Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ hv))
    exact (hold v hvS3).trans (T.original_precolours_fixed v hv)
  · intro v hv
    obtain ⟨hvU, hvPre⟩ := Finset.mem_sdiff.mp hv
    by_cases hvS3 : v ∈ T.S3
    · change paintParts Finset.univ Q f T.colour v ∉ D.template.forbidden v
      rw [hold v hvS3]
      exact T.old_forbidden_avoided v hvS3 hvPre
    · have hvY : v ∈ Finset.univ.biUnion Q := by
        have hvFull : v ∈ T.S3 ∪ Finset.univ.biUnion Q := by rw [hdom]; exact hvU
        exact (Finset.mem_union.mp hvFull).resolve_left hvS3
      obtain ⟨i, _, hvi⟩ := Finset.mem_biUnion.mp hvY
      change paintParts Finset.univ Q f T.colour v ∉ D.template.forbidden v
      rw [paintParts_on_part Finset.univ Q f T.colour hQ i (Finset.mem_univ _) v hvi]
      exact (allowedPalette_mem (hfL i)).2 v hvi

end ThirdStage

/-- Full chromatic-template contradiction, completing Nguyen Lemma4.1
with all graph, palette and template constructions already proved. -/
theorem chromatic_context_impossible (D : ChromaticContext G C U k m)
    (hm : m ≤ C.card - 2 * k + 2) (hkd : k ≤ 16 * (C.card - 3 * k + 1)) : False := by
  obtain ⟨M⟩ := exists_maximal_stage D
  obtain ⟨T⟩ := exists_third_stage M
  obtain ⟨f, hf, hfL⟩ := T.final_part_representatives hm hkd
  exact D.witness.2.2 (T.respects_of_final_representatives f hf hfL)

end
end HadwigerConstant.Nguyen
