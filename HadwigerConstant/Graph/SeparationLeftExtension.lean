import HadwigerConstant.Graph.SeparationInduce

/-!
# Extending an inner near-side split across the old far side

In Section4, once the completed separator X lies in the inner far side,
that side is united with the original far side. The exact new near side,
separator and strict decrease below support minimal-rigid-separation choice.
-/

set_option autoImplicit false
namespace HadwigerConstant.Graph.Separation

open scoped Classical
universe u
variable {V : Type u} [Fintype V] [DecidableEq V] {G : SimpleGraph V}

/-- Enlarge the inner right side by the original right side. -/
def extendFar (S : Separation G) (T : Separation (G.induce (S.left : Set V)))
    (hsep : S.separator ⊆ T.right.image Subtype.val) : Separation G :=
  (S.flip.liftRight T.flip (by
    simpa only [separator, flip, Finset.inter_comm] using hsep)).flip

@[simp] lemma extendFar_left (S : Separation G) (T : Separation (G.induce (S.left : Set V)))
    (hsep : S.separator ⊆ T.right.image Subtype.val) :
    (S.extendFar T hsep).left = T.left.image Subtype.val := rfl

@[simp] lemma extendFar_right (S : Separation G) (T : Separation (G.induce (S.left : Set V)))
    (hsep : S.separator ⊆ T.right.image Subtype.val) :
    (S.extendFar T hsep).right = S.right ∪ T.right.image Subtype.val := rfl

lemma extendFar_separator (S : Separation G) (T : Separation (G.induce (S.left : Set V)))
    (hsep : S.separator ⊆ T.right.image Subtype.val) :
    (S.extendFar T hsep).separator = T.separator.image Subtype.val := by
  have h := S.flip.liftRight_separator T.flip (by
    simpa only [separator, flip, Finset.inter_comm] using hsep)
  let L := S.flip.liftRight T.flip (by
    simpa only [separator, flip, Finset.inter_comm] using hsep)
  change L.right ∩ L.left = (T.left ∩ T.right).image Subtype.val
  change L.left ∩ L.right = (T.right ∩ T.left).image Subtype.val at h
  calc
    L.right ∩ L.left = L.left ∩ L.right := Finset.inter_comm _ _
    _ = (T.right ∩ T.left).image Subtype.val := h
    _ = (T.left ∩ T.right).image Subtype.val := congrArg
      (fun F : Finset (S.left : Set V) => F.image Subtype.val)
      (Finset.inter_comm T.right T.left)

lemma extendFar_order (S : Separation G) (T : Separation (G.induce (S.left : Set V)))
    (hsep : S.separator ⊆ T.right.image Subtype.val) :
    (S.extendFar T hsep).order = T.order := by
  rw [order, extendFar_separator, Finset.card_image_of_injective _ Subtype.val_injective]
  rfl

lemma extendFar_nontrivial (S : Separation G) (T : Separation (G.induce (S.left : Set V)))
    (hsep : S.separator ⊆ T.right.image Subtype.val) (hT : T.Nontrivial) :
    (S.extendFar T hsep).Nontrivial := by
  have hTf : T.flip.Nontrivial := ⟨hT.2, hT.1⟩
  have h := S.flip.liftRight_nontrivial T.flip (by
    simpa only [separator, flip, Finset.inter_comm] using hsep) hTf
  exact ⟨h.2, h.1⟩

/-- The new near side is strictly smaller, not merely a proper subset
asserted informally. The image map is injective on the actual vertices. -/
lemma extendFar_left_card_lt (S : Separation G) (T : Separation (G.induce (S.left : Set V)))
    (hsep : S.separator ⊆ T.right.image Subtype.val) (hT : T.Nontrivial) :
    (S.extendFar T hsep).left.card < S.left.card := by
  rw [extendFar_left, Finset.card_image_of_injective _ Subtype.val_injective]
  have h := T.flip.right_card_lt (show T.flip.Nontrivial from ⟨hT.2, hT.1⟩)
  have h' : T.left.card < Nat.card (S.left : Set V) := by
    simpa only [flip, ← Nat.card_eq_fintype_card] using h
  have hc : Nat.card (S.left : Set V) = S.left.card := by
    rw [Nat.card_eq_fintype_card, ← Set.toFinset_card, Finset.toFinset_coe]
  simpa only [hc] using h'

end HadwigerConstant.Graph.Separation
