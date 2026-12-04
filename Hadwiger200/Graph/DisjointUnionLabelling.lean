import Mathlib

/-!
# Labelling a disjoint union of actual roots

The injection used in8.7 combines an injectively chosen root family
with the actual pair-end set. Their disjointness is proved before this
lemma is applied. Both prescribed label maps are preserved exactly.
-/

set_option autoImplicit false
namespace HadwigerConstant.Graph
open scoped Classical
universe u v w z

/-- Join two injections whose original vertex sets are disjoint. -/
theorem exists_disjoint_union_labelling
    {V : Type u} [DecidableEq V] {I : Type v} [Fintype I]
    {K : Type w} {J : Type z}
    (f : I ↪ V) (Z : Finset V) (hf : ∀ i, f i ∉ Z)
    (c : I ↪ K) (eZ : Z ↪ J) :
    ∃ pi : ↥((Finset.univ.image f ∪ Z) : Finset V) ↪ (K ⊕ J),
      (∀ i, pi ⟨f i, Finset.mem_union_left _ (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩)⟩ = Sum.inl (c i)) ∧
      (∀ z : Z, pi ⟨z.val, Finset.mem_union_right _ z.property⟩ = Sum.inr (eZ z)) := by
  classical
  let X := Finset.univ.image f ∪ Z
  let toX : I ⊕ Z → X := Sum.elim
    (fun i => ⟨f i, Finset.mem_union_left _ (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩)⟩)
    (fun z => ⟨z.val, Finset.mem_union_right _ z.property⟩)
  have hbij : Function.Bijective toX := by
    constructor
    · intro x y hxy
      cases x with
      | inl i =>
          cases y with
          | inl j => exact congrArg Sum.inl (f.injective (congrArg Subtype.val hxy))
          | inr z =>
              have hv : f i = z.val := congrArg (fun x : X => x.val) hxy
              exact (hf i (hv.symm ▸ z.property)).elim
      | inr z =>
          cases y with
          | inl j =>
              have hv : z.val = f j := congrArg (fun x : X => x.val) hxy
              exact (hf j (hv ▸ z.property)).elim
          | inr w => exact congrArg Sum.inr (Subtype.ext (congrArg (fun x : X => x.val) hxy))
    · intro x
      rcases Finset.mem_union.mp x.property with hx | hx
      · obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hx
        exact ⟨Sum.inl i, Subtype.ext hi⟩
      · exact ⟨Sum.inr ⟨x.val, hx⟩, rfl⟩
  let e : (I ⊕ Z) ≃ X := Equiv.ofBijective toX hbij
  let pi : X ↪ K ⊕ J := e.symm.toEmbedding.trans (Function.Embedding.sumMap c eZ)
  refine ⟨pi, ?_, ?_⟩
  · intro i
    have hi : e.symm ⟨f i, Finset.mem_union_left _ (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩)⟩ = Sum.inl i :=
      e.symm_apply_eq.mpr rfl
    change Sum.map c eZ (e.symm _) = Sum.inl (c i)
    rw [hi]
    rfl
  · intro z
    have hz : e.symm ⟨z.val, Finset.mem_union_right _ z.property⟩ = Sum.inr z :=
      e.symm_apply_eq.mpr rfl
    change Sum.map c eZ (e.symm _) = Sum.inr (eZ z)
    rw [hz]
    rfl

end HadwigerConstant.Graph
