import HadwigerConstant.Wollan.ModelBoundary

/-!
# Coverage, roots and branches missing the separator

These are the remaining literal-set facts used to reconstruct Wollan's
rooted model after the two-coloured matching has selected its leaf pieces.
-/

set_option autoImplicit false
namespace HadwigerConstant.Wollan
open Graph
open scoped Classical
universe u v
variable {V : Type u} {I : Type v} [Fintype V] [DecidableEq V]
  {G H : SimpleGraph V} {K : SimpleGraph I}

abbrev ModelFree (M : MinorModel H K) (Z : Finset V) :=
  {i : I // ¬ (modelBoundary M Z i).Nonempty}

theorem modelFree_avoids (M : MinorModel H K) (Z : Finset V) (i : ModelFree M Z)
    {x : V} (hx : x ∈ M.branch i.val) : x ∉ Z := by
  intro hxZ
  exact i.property ⟨x, Finset.mem_inter.mpr
    ⟨(mem_modelBranchVertices M i.val x).mpr hx, hxZ⟩⟩

theorem modelFree_connected (M : MinorModel H K) (Z : Finset V)
    (hOriginal : ∀ x, x ∉ Z → ∀ y, H.Adj x y → G.Adj x y) (i : ModelFree M Z) :
    (G.induce (M.branch i.val)).Connected := by
  let f : H.induce (M.branch i.val) →g G.induce (M.branch i.val) :=
    { toFun := id
      map_rel' := fun {x y} hxy => hOriginal x.val
        (modelFree_avoids M Z i x.property) y.val hxy }
  exact (M.connected i.val).map f Function.surjective_id

theorem modelPiece_cover (M : MinorModel H K) (Z : Finset V)
    (hOriginal : ∀ x, x ∉ Z → ∀ y, H.Adj x y → G.Adj x y)
    (i : ModelTouch M Z) {x : V} (hx : x ∈ M.branch i.val) :
    ∃ p : ModelPort M Z, p.1 = i ∧ x ∈ modelPiece M Z hOriginal p := by
  obtain ⟨b, hb⟩ := (modelSplit M Z hOriginal i).covers x
    ((mem_modelBranchVertices M i.val x).mpr hx)
  exact ⟨⟨i, b⟩, rfl, hb⟩

theorem modelAnchor_injective (M : MinorModel H K) (Z : Finset V)
    (hOriginal : ∀ x, x ∉ Z → ∀ y, H.Adj x y → G.Adj x y)
    (r : I → V) (hr : M.RootedAt r) :
    Function.Injective (modelAnchor M Z hOriginal r hr) := by
  intro i j hij
  exact congrArg (fun p : ModelPort M Z => p.1) hij

theorem modelPiece_root_unique (M : MinorModel H K) (Z : Finset V)
    (hOriginal : ∀ x, x ∉ Z → ∀ y, H.Adj x y → G.Adj x y)
    (r : I → V) (hr : M.RootedAt r) (p : ModelPort M Z)
    (hx : r p.1.val ∈ modelPiece M Z hOriginal p) :
    p = modelAnchor M Z hOriginal r hr p.1 := by
  have he := (modelSplit M Z hOriginal p.1).root_anchor_unique (r p.1.val)
    ((mem_modelBranchVertices M p.1.val _).mpr (hr p.1.val)) p.2 hx
  exact Sigma.ext rfl (heq_of_eq he)

abbrev ModelLeaf (M : MinorModel H K) (Z : Finset V)
    (hOriginal : ∀ x, x ∉ Z → ∀ y, H.Adj x y → G.Adj x y)
    (r : I → V) (hr : M.RootedAt r) :=
  {p : ModelPort M Z // p ≠ modelAnchor M Z hOriginal r hr p.1}

theorem modelLeaf_ne_anchor (M : MinorModel H K) (Z : Finset V)
    (hOriginal : ∀ x, x ∉ Z → ∀ y, H.Adj x y → G.Adj x y)
    (r : I → V) (hr : M.RootedAt r)
    (p : ModelLeaf M Z hOriginal r hr) (i : ModelTouch M Z) :
    p.val ≠ modelAnchor M Z hOriginal r hr i := by
  intro he
  have hi : p.val.1 = i := congrArg (fun p : ModelPort M Z => p.1) he
  exact p.property (he.trans (congrArg (modelAnchor M Z hOriginal r hr) hi.symm))

end HadwigerConstant.Wollan
