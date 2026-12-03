import HadwigerConstant.Graph.IsoInvariants

/-! # Flattening an actual induced subgraph of an induced graph -/

set_option autoImplicit false
namespace HadwigerConstant.Graph
open scoped Classical
universe u
variable {V : Type u} (G : SimpleGraph V)

noncomputable def flatSet (A : Finset V) (B : Finset (A : Set V)) : Finset V := B.image Subtype.val

lemma flatSet_card (A : Finset V) (B : Finset (A : Set V)) : (flatSet A B).card = B.card :=
  Finset.card_image_of_injective _ Subtype.val_injective

lemma flatSet_subset (A : Finset V) (B : Finset (A : Set V)) : flatSet A B ⊆ A := by
  intro v hv
  obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp hv
  exact b.property

lemma flatSet_nonempty (A : Finset V) (B : Finset (A : Set V)) (hB : B.Nonempty) :
    (flatSet A B).Nonempty := hB.image _

noncomputable def flattenIso (A : Finset V) (B : Finset (A : Set V)) :
    (G.induce (A : Set V)).induce (B : Set (A : Set V)) ≃g G.induce (flatSet A B : Set V) where
  toEquiv := Equiv.ofBijective
    (fun x => (⟨x.val.val, Finset.mem_image.mpr ⟨x.val, x.property, rfl⟩⟩ : (flatSet A B : Set V)))
    ⟨by intro x y he; exact Subtype.ext (Subtype.ext (congrArg (fun z : (flatSet A B : Set V) => z.val) he)), by
      intro v
      obtain ⟨b, hb, heq⟩ := Finset.mem_image.mp v.property
      exact ⟨⟨b, hb⟩, Subtype.ext heq⟩⟩
  map_rel_iff' := by intro x y; rfl

end HadwigerConstant.Graph
