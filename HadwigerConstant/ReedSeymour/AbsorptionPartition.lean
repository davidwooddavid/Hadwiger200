import HadwigerConstant.ReedSeymour.RefinementNeighbours

/-! # Absorbing vertices of one part into an old neighbouring part -/

set_option autoImplicit false
namespace HadwigerConstant.ReedSeymour
open Graph
open scoped Classical
universe u
variable {V : Type u} [Fintype V] [DecidableEq V] {G : SimpleGraph V}

noncomputable def absorptionInside (X A U : Finset V) : Finpartition (X ∪ A) :=
  (inducedComponentPartition G (X \ U)).extendOfLE
    (Finset.sdiff_subset.trans Finset.subset_union_left)

lemma absorptionInside_parts {X A U : Finset V} (hU : U ⊆ X)
    (hAX : Disjoint A X) (hA : A.Nonempty) :
    (absorptionInside (G := G) X A U).parts =
      insert (A ∪ U) (inducedComponentPartition G (X \ U)).parts := by
  have hlt : X \ U ⊂ X ∪ A := by
    refine Finset.ssubset_iff_subset_ne.mpr
      ⟨Finset.sdiff_subset.trans Finset.subset_union_left, ?_⟩
    intro he
    obtain ⟨a, ha⟩ := hA
    have ha' : a ∈ X \ U := he.symm ▸ Finset.mem_union_right X ha
    exact Finset.disjoint_left.mp hAX ha (Finset.mem_sdiff.mp ha').1
  rw [absorptionInside, Finpartition.parts_extendOfLE_of_lt
    (inducedComponentPartition G (X \ U)) hlt]
  have he : (X ∪ A) \ (X \ U) = A ∪ U := by
    ext v
    simp only [Finset.mem_sdiff, Finset.mem_union]
    constructor
    · rintro ⟨hx | ha, hn⟩
      · exact Or.inr (by by_contra hu; exact hn ⟨hx, hu⟩)
      · exact Or.inl ha
    · rintro (ha | hu)
      · exact ⟨Or.inr ha, fun hh => Finset.disjoint_left.mp hAX ha hh.1⟩
      · exact ⟨Or.inl (hU hu), fun hh => hh.2 hu⟩
  rw [he]

noncomputable def absorbPart (P : VertexPartition V) (X A : Finset V)
    (hX : X ∈ P.parts) (hA : A ∈ P.parts) (U : Finset V) : VertexPartition V :=
  splicePartition P {X, A} (by simp only [Finset.insert_subset_iff,
    Finset.singleton_subset_iff]; exact ⟨hX, hA⟩)
    ((absorptionInside (G := G) X A U).copy (by simp))

lemma absorbPart_mem_iff (P : VertexPartition V) {X A U Y : Finset V}
    (hX : X ∈ P.parts) (hA : A ∈ P.parts) (hAX : A ≠ X) (hU : U ⊆ X) :
    Y ∈ (absorbPart (G := G) P X A hX hA U).parts ↔
      (Y ∈ P.parts ∧ Y ≠ X ∧ Y ≠ A) ∨ Y = A ∪ U ∨
        Y ∈ (inducedComponentPartition G (X \ U)).parts := by
  have hd : Disjoint A X := P.disjoint hA hX hAX
  have hp := absorptionInside_parts (G := G) (A := A) hU hd (P.nonempty_of_mem_parts hA)
  change Y ∈ (P.parts \ {X, A}) ∪ (absorptionInside (G := G) X A U).parts ↔ _
  rw [hp]
  simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_insert,
    Finset.mem_singleton, not_or]

/-- The old core is retained with just the absorbing old part enlarged. -/
def absorbedOldPart (A U Y : Finset V) : Finset V := if Y = A then A ∪ U else Y

omit [Fintype V] in
lemma absorbedOldPart_subset {A U Y : Finset V} : Y ⊆ absorbedOldPart A U Y := by
  by_cases h : Y = A <;> simp [absorbedOldPart, h]

lemma absorbedOldPart_recover (P : VertexPartition V) {X A U Y : Finset V}
    (hX : X ∈ P.parts) (_hA : A ∈ P.parts) (_hAX : A ≠ X)
    (hY : Y ∈ P.parts) (hYX : Y ≠ X) (hU : U ⊆ X) :
    absorbedOldPart A U Y \ X = Y := by
  have hYXdis : Disjoint Y X := P.disjoint hY hX hYX
  by_cases hYA : Y = A
  · rw [absorbedOldPart, if_pos hYA]
    rw [hYA] at hYXdis ⊢
    ext v
    simp only [Finset.mem_sdiff, Finset.mem_union]
    constructor
    · rintro ⟨hv | hv, hn⟩
      · exact hv
      · exact (hn (hU hv)).elim
    · intro hv
      exact ⟨Or.inl hv, fun hh => Finset.disjoint_left.mp hYXdis hv hh⟩
  · simpa only [absorbedOldPart, if_neg hYA] using Finset.sdiff_eq_self_iff_disjoint.mpr hYXdis

lemma absorbedOldPart_mem (P : VertexPartition V) {X A U Y : Finset V}
    (hX : X ∈ P.parts) (hA : A ∈ P.parts) (hAX : A ≠ X)
    (hY : Y ∈ P.parts) (hYX : Y ≠ X) (hU : U ⊆ X) :
    absorbedOldPart A U Y ∈ (absorbPart (G := G) P X A hX hA U).parts := by
  by_cases hYA : Y = A
  · simp only [absorbedOldPart, if_pos hYA]
    exact (absorbPart_mem_iff P hX hA hAX hU).mpr (Or.inr (Or.inl rfl))
  · simp only [absorbedOldPart, if_neg hYA]
    exact (absorbPart_mem_iff P hX hA hAX hU).mpr (Or.inl ⟨hY, hYX, hYA⟩)

end HadwigerConstant.ReedSeymour
