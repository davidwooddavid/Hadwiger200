import HadwigerConstant.Wollan.ModelBoundaryCover
import HadwigerConstant.Wollan.NeighbourMatching
import HadwigerConstant.Wollan.IndexedLabelling

/-!
# The exact separator labelling from anchors and matched leaves

Wollan Lemma3.2 assigns old target labels to anchors and assigns each
matched leaf the label of its boundary-free partner. Both assignments
are injective. Their extension labels every separator vertex while
preserving all the prescribed labels.
-/

set_option autoImplicit false
namespace HadwigerConstant.Wollan
open Graph
open scoped Classical
universe u v w
variable {V : Type u} {I : Type v} {W : Type w}
  [Fintype V] [DecidableEq V] [Fintype I] [DecidableEq I]
  {G H : SimpleGraph V} {K : SimpleGraph I}

abbrev BoundaryLabelIndex (M : MinorModel H K) (Z : Finset V)
    (hOriginal : ∀ x, x ∉ Z → ∀ y, H.Adj x y → G.Adj x y)
    (r : I → V) (hr : M.RootedAt r)
    (N : Finset (ModelLeaf M Z hOriginal r hr × ModelFree M Z)) :=
  ModelTouch M Z ⊕ N

noncomputable def boundaryIndexPort (M : MinorModel H K) (Z : Finset V)
    (hOriginal : ∀ x, x ∉ Z → ∀ y, H.Adj x y → G.Adj x y)
    (r : I → V) (hr : M.RootedAt r)
    (N : Finset (ModelLeaf M Z hOriginal r hr × ModelFree M Z)) :
    BoundaryLabelIndex M Z hOriginal r hr N → ModelPort M Z :=
  Sum.elim (modelAnchor M Z hOriginal r hr) (fun e => e.val.1.val)

theorem boundaryIndexPort_injective (M : MinorModel H K) (Z : Finset V)
    (hOriginal : ∀ x, x ∉ Z → ∀ y, H.Adj x y → G.Adj x y)
    (r : I → V) (hr : M.RootedAt r)
    (N : Finset (ModelLeaf M Z hOriginal r hr × ModelFree M Z)) (hN : PairMatching N) :
    Function.Injective (boundaryIndexPort M Z hOriginal r hr N) := by
  intro a b he
  cases a with
  | inl i => cases b with
    | inl j => exact congrArg Sum.inl (modelAnchor_injective M Z hOriginal r hr he)
    | inr f => exact (modelLeaf_ne_anchor M Z hOriginal r hr f.val.1 i he.symm).elim
  | inr e => cases b with
    | inl j => exact (modelLeaf_ne_anchor M Z hOriginal r hr e.val.1 j he).elim
    | inr f =>
      have hef := hN.left_unique e.val e.property f.val f.property (Subtype.ext he)
      exact congrArg Sum.inr (Subtype.ext hef)

noncomputable def boundaryIndexEmbedding (M : MinorModel H K) (Z : Finset V)
    (hOriginal : ∀ x, x ∉ Z → ∀ y, H.Adj x y → G.Adj x y)
    (r : I → V) (hr : M.RootedAt r)
    (N : Finset (ModelLeaf M Z hOriginal r hr × ModelFree M Z)) (hN : PairMatching N) :
    BoundaryLabelIndex M Z hOriginal r hr N ↪ Z where
  toFun a := ⟨modelPortValue M Z (boundaryIndexPort M Z hOriginal r hr N a),
    modelPortValue_mem M Z _⟩
  inj' := by
    intro a b he
    exact boundaryIndexPort_injective M Z hOriginal r hr N hN
      (modelPortValue_injective M Z (congrArg Subtype.val he))

noncomputable def boundaryTargetEmbedding (M : MinorModel H K) (Z : Finset V)
    (hOriginal : ∀ x, x ∉ Z → ∀ y, H.Adj x y → G.Adj x y)
    (r : I → V) (hr : M.RootedAt r)
    (N : Finset (ModelLeaf M Z hOriginal r hr × ModelFree M Z)) (hN : PairMatching N)
    (pi : I ↪ W) : BoundaryLabelIndex M Z hOriginal r hr N ↪ W where
  toFun := Sum.elim (fun i => pi i.val) (fun e => pi e.val.2.val)
  inj' := by
    intro a b he
    cases a with
    | inl i => cases b with
      | inl j => exact congrArg Sum.inl (Subtype.ext (pi.injective he))
      | inr f =>
        have hi : i.val = f.val.2.val := pi.injective he
        exact (f.val.2.property (hi ▸ i.property)).elim
    | inr e => cases b with
      | inl j =>
        have hj : e.val.2.val = j.val := pi.injective he
        exact (e.val.2.property (hj.symm ▸ j.property)).elim
      | inr f =>
        have hef := hN.right_unique e.val e.property f.val f.property
          (Subtype.ext (pi.injective he))
        exact congrArg Sum.inr (Subtype.ext hef)

/-- Every separator vertex receives a target label, and the anchor and
matching labels are unchanged by the extension. -/
theorem exists_boundary_labelling [Fintype W]
    (M : MinorModel H K) (Z : Finset V)
    (hOriginal : ∀ x, x ∉ Z → ∀ y, H.Adj x y → G.Adj x y)
    (r : I → V) (hr : M.RootedAt r)
    (N : Finset (ModelLeaf M Z hOriginal r hr × ModelFree M Z)) (hN : PairMatching N)
    (pi : I ↪ W) (hcard : Z.card ≤ Fintype.card W) :
    ∃ phi : Z ↪ W,
      (∀ i : ModelTouch M Z,
        phi ⟨modelPortValue M Z (modelAnchor M Z hOriginal r hr i),
          modelPortValue_mem M Z _⟩ = pi i.val) ∧
      ∀ e ∈ N,
        phi ⟨modelPortValue M Z e.1.val, modelPortValue_mem M Z _⟩ = pi e.2.val := by
  have hc : Fintype.card Z ≤ Fintype.card W := by simpa only [Fintype.card_coe] using hcard
  obtain ⟨phi, hphi⟩ := exists_embedding_extending_indexed hc
    (boundaryIndexEmbedding M Z hOriginal r hr N hN)
    (boundaryTargetEmbedding M Z hOriginal r hr N hN pi)
  refine ⟨phi, ?_, ?_⟩
  · intro i
    exact hphi (.inl i)
  · intro e he
    exact hphi (.inr ⟨e, he⟩)

end HadwigerConstant.Wollan
