import HadwigerConstant.Graph.Separation

/-!
# Nested separations and their actual induced vertex sets

Section4 chooses an inclusion-minimal violating far side. A separation
inside that far side, rooted at its boundary, extends to a separation of
the original graph. This file records the exact sides, separator, far
vertices and strict decrease used in that argument.
-/

set_option autoImplicit false
namespace HadwigerConstant.Graph.Separation

open scoped Classical
universe u
variable {V : Type u} [Fintype V] [DecidableEq V] {G : SimpleGraph V}

/-- Extend a separation of the induced right side by putting the original
left side on its left. The boundary must lie in the inner left side. -/
def liftRight (S : Separation G) (T : Separation (G.induce (S.right : Set V)))
    (hsep : S.separator ⊆ T.left.image Subtype.val) : Separation G where
  left := S.left ∪ T.left.image Subtype.val
  right := T.right.image Subtype.val
  cover := by
    ext v
    simp only [Finset.mem_union, Finset.mem_image, Finset.mem_univ, iff_true]
    rcases S.mem_left_or_right v with hv | hv
    · exact Or.inl (Or.inl hv)
    · rcases T.mem_left_or_right ⟨v, hv⟩ with h | h
      · exact Or.inl (Or.inr ⟨⟨v, hv⟩, h, rfl⟩)
      · exact Or.inr ⟨⟨v, hv⟩, h, rfl⟩
  no_cross := by
    intro x hx hxr y hy hyl hxy
    obtain ⟨y', hy', rfl⟩ := Finset.mem_image.mp hy
    have hynleft : y'.val ∉ S.left := fun h => hyl (Finset.mem_union_left _ h)
    have hyninner : y' ∉ T.left := fun h => hyl
      (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨y', h, rfl⟩))
    by_cases hxright : x ∈ S.right
    · let x' : (S.right : Set V) := ⟨x, hxright⟩
      have hxinner : x' ∈ T.left := by
        rcases Finset.mem_union.mp hx with h | h
        · obtain ⟨z, hz, heq⟩ := Finset.mem_image.mp (hsep (Finset.mem_inter.mpr ⟨h, hxright⟩))
          exact (Subtype.ext heq : z = x') ▸ hz
        · obtain ⟨z, hz, heq⟩ := Finset.mem_image.mp h
          exact (Subtype.ext heq : z = x') ▸ hz
      have hxninner : x' ∉ T.right := fun h => hxr (Finset.mem_image.mpr ⟨x', h, rfl⟩)
      exact T.no_cross x' hxinner hxninner y' hy' hyninner hxy
    · have hxleft : x ∈ S.left := by
        rcases Finset.mem_union.mp hx with h | h
        · exact h
        · obtain ⟨z, _, rfl⟩ := Finset.mem_image.mp h
          exact (hxright z.property).elim
      exact S.no_cross x hxleft hxright y'.val y'.property hynleft hxy

lemma liftRight_separator (S : Separation G) (T : Separation (G.induce (S.right : Set V)))
    (hsep : S.separator ⊆ T.left.image Subtype.val) :
    (S.liftRight T hsep).separator = T.separator.image Subtype.val := by
  ext v
  constructor
  · intro hv
    obtain ⟨hl, hr⟩ := Finset.mem_inter.mp hv
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hr
    have hxl : x ∈ T.left := by
      rcases Finset.mem_union.mp hl with h | h
      · obtain ⟨y, hy, heq⟩ := Finset.mem_image.mp (hsep (Finset.mem_inter.mpr ⟨h, x.property⟩))
        exact (Subtype.ext heq : y = x) ▸ hy
      · obtain ⟨y, hy, heq⟩ := Finset.mem_image.mp h
        exact (Subtype.ext heq : y = x) ▸ hy
    exact Finset.mem_image.mpr ⟨x, Finset.mem_inter.mpr ⟨hxl, hx⟩, rfl⟩
  · intro hv
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hv
    obtain ⟨hxl, hxr⟩ := Finset.mem_inter.mp hx
    exact Finset.mem_inter.mpr ⟨Finset.mem_union_right _ (Finset.mem_image.mpr ⟨x, hxl, rfl⟩),
      Finset.mem_image.mpr ⟨x, hxr, rfl⟩⟩

lemma liftRight_order (S : Separation G) (T : Separation (G.induce (S.right : Set V)))
    (hsep : S.separator ⊆ T.left.image Subtype.val) :
    (S.liftRight T hsep).order = T.order := by
  rw [order, S.liftRight_separator T hsep, Finset.card_image_of_injective _ Subtype.val_injective]
  rfl

/-- No original left-side vertex is added to the far vertices. -/
lemma liftRight_far (S : Separation G) (T : Separation (G.induce (S.right : Set V)))
    (hsep : S.separator ⊆ T.left.image Subtype.val) :
    (S.liftRight T hsep).right \ (S.liftRight T hsep).left =
      (T.right \ T.left).image Subtype.val := by
  ext v
  constructor
  · intro hv
    obtain ⟨hr, hl⟩ := Finset.mem_sdiff.mp hv
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hr
    exact Finset.mem_image.mpr ⟨x, Finset.mem_sdiff.mpr ⟨hx, fun h => hl
      (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨x, h, rfl⟩))⟩, rfl⟩
  · intro hv
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hv
    obtain ⟨hxr, hxl⟩ := Finset.mem_sdiff.mp hx
    refine Finset.mem_sdiff.mpr ⟨Finset.mem_image.mpr ⟨x, hxr, rfl⟩, ?_⟩
    intro h
    rcases Finset.mem_union.mp h with h | h
    · obtain ⟨y, hy, heq⟩ := Finset.mem_image.mp (hsep (Finset.mem_inter.mpr ⟨h, x.property⟩))
      exact hxl ((Subtype.ext heq : y = x) ▸ hy)
    · obtain ⟨y, hy, heq⟩ := Finset.mem_image.mp h
      exact hxl ((Subtype.ext heq : y = x) ▸ hy)

lemma liftRight_nontrivial (S : Separation G) (T : Separation (G.induce (S.right : Set V)))
    (hsep : S.separator ⊆ T.left.image Subtype.val) (hT : T.Nontrivial) :
    (S.liftRight T hsep).Nontrivial := by
  constructor
  · obtain ⟨x, hx⟩ := hT.1
    obtain ⟨hxl, hxr⟩ := Finset.mem_sdiff.mp hx
    refine ⟨x.val, Finset.mem_sdiff.mpr ⟨Finset.mem_union_right _
      (Finset.mem_image.mpr ⟨x, hxl, rfl⟩), ?_⟩⟩
    intro h
    obtain ⟨y, hy, heq⟩ := Finset.mem_image.mp h
    exact hxr ((Subtype.ext heq : y = x) ▸ hy)
  · rw [S.liftRight_far T hsep]
    exact hT.2.image _

/-- A nontrivial inner separation has a strictly smaller far side. -/
lemma liftRight_right_card_lt (S : Separation G) (T : Separation (G.induce (S.right : Set V)))
    (hsep : S.separator ⊆ T.left.image Subtype.val) (hT : T.Nontrivial) :
    (S.liftRight T hsep).right.card < S.right.card := by
  apply Finset.card_lt_card
  apply Finset.ssubset_iff_subset_ne.mpr
  refine ⟨?_, ?_⟩
  · intro v hv
    obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hv
    exact x.property
  · intro heq
    obtain ⟨x, hx⟩ := hT.1
    have hxR : x.val ∈ (S.liftRight T hsep).right := by
      rw [heq]
      exact x.property
    obtain ⟨y, hy, heq⟩ := Finset.mem_image.mp hxR
    exact (Finset.mem_sdiff.mp hx).2 ((Subtype.ext heq : y = x) ▸ hy)

/-- Either side of a nontrivial separation has strictly fewer vertices
than the ambient graph, as required by induced-pair minimality. -/
lemma right_card_lt (S : Separation G) (hS : S.Nontrivial) :
    S.right.card < Fintype.card V := by
  rw [← Finset.card_univ]
  apply Finset.card_lt_card
  apply Finset.ssubset_iff_subset_ne.mpr
  refine ⟨Finset.subset_univ _, ?_⟩
  intro heq
  obtain ⟨v, hv⟩ := hS.1
  exact (Finset.mem_sdiff.mp hv).2 (heq ▸ Finset.mem_univ v)

end HadwigerConstant.Graph.Separation
