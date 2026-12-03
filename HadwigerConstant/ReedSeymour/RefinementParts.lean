import HadwigerConstant.ReedSeymour.RefinementPartition

/-! # Placement and support of the actual one-part refinement -/

set_option autoImplicit false
namespace HadwigerConstant.ReedSeymour
open Graph
open scoped Classical
universe u
variable {V : Type u} [Fintype V] [DecidableEq V] {G : SimpleGraph V}

lemma refinePart_mem_iff (P : VertexPartition V) {X U Y : Finset V}
    (hX : X ∈ P.parts) (hU : U ⊆ X) (hne : U.Nonempty) :
    Y ∈ (refinePart (G := G) P X hX U).parts ↔
      (Y ∈ P.parts ∧ Y ≠ X) ∨ Y = U ∨
        Y ∈ (inducedComponentPartition G (X \ U)).parts := by
  rw [refinePart_parts P hX hU hne]
  simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_singleton, Finset.mem_insert]

lemma refinePart_old_mem (P : VertexPartition V) {X U Y : Finset V}
    (hX : X ∈ P.parts) (hU : U ⊆ X) (hne : U.Nonempty)
    (hY : Y ∈ P.parts) (hYX : Y ≠ X) :
    Y ∈ (refinePart (G := G) P X hX U).parts :=
  (refinePart_mem_iff P hX hU hne).mpr (Or.inl ⟨hY, hYX⟩)

lemma refinePart_new_subset (P : VertexPartition V) {X U Y : Finset V}
    (hX : X ∈ P.parts) (hU : U ⊆ X) (hne : U.Nonempty)
    (hY : Y ∈ (refinePart (G := G) P X hX U).parts)
    (hYold : ¬ (Y ∈ P.parts ∧ Y ≠ X)) : Y ⊆ X := by
  rcases (refinePart_mem_iff P hX hU hne).mp hY with h | rfl | h
  · exact (hYold h).elim
  · exact hU
  · exact ((inducedComponentPartition G (X \ U)).subset h).trans Finset.sdiff_subset

lemma refinePart_connected (P : VertexPartition V) {X U : Finset V}
    (hX : X ∈ P.parts) (hU : U ⊆ X) (hne : U.Nonempty)
    (hP : ConnectedParts G P) (hc : (G.induce (U : Set V)).Connected) :
    ConnectedParts G (refinePart (G := G) P X hX U) := by
  intro Y
  rcases (refinePart_mem_iff P hX hU hne).mp Y.property with h | he | h
  · exact hP ⟨Y.val, h.1⟩
  · rw [he]
    exact hc
  · exact inducedComponentPartition_connected G (X \ U) ⟨Y.val, h⟩

/-- Every old egg is retained, and the new egg supplies a vertex that was
outside the old support. This is literal strict support growth. -/
theorem refinePart_support_strict (w : V → ℝ) (P : VertexPartition V) {X U : Finset V}
    (hX : X ∈ P.parts) (hU : U ⊆ X) (hne : U.Nonempty)
    (hXegg : ¬ IsEgg G w X) (hUegg : IsEgg G w U) :
    eggSupport G w P ⊂ eggSupport G w (refinePart (G := G) P X hX U) := by
  apply Finset.ssubset_iff_subset_ne.mpr
  have hsub : eggSupport G w P ⊆ eggSupport G w (refinePart (G := G) P X hX U) := by
    intro v hv
    obtain ⟨Y, hY, hvY⟩ := (mem_eggSupport w P v).mp hv
    have hYX : Y.val ≠ X := fun he => hXegg (he ▸ hY)
    exact (mem_eggSupport w _ v).mpr
      ⟨⟨Y.val, refinePart_old_mem P hX hU hne Y.property hYX⟩, hY, hvY⟩
  refine ⟨hsub, ?_⟩
  intro he
  obtain ⟨v, hv⟩ := hne
  have hvnew : v ∈ eggSupport G w (refinePart (G := G) P X hX U) :=
    (mem_eggSupport w _ v).mpr
      ⟨⟨U, (refinePart_mem_iff P hX hU ⟨v, hv⟩).mpr (Or.inr (Or.inl rfl))⟩, hUegg, hv⟩
  obtain ⟨Y, hY, hvY⟩ := (mem_eggSupport w P v).mp (he.symm ▸ hvnew)
  have hYX := P.eq_of_mem_parts Y.property hX hvY (hU hv)
  exact hXegg (hYX ▸ hY)

end HadwigerConstant.ReedSeymour
