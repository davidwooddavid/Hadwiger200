import HadwigerConstant.Wollan.BoundarySplitting
import HadwigerConstant.Graph.MinorModel

/-!
# Actual boundary pieces of a partial rooted model

In Wollan Lemma3.2, every old branch meeting the separator is split into
connected pieces with exactly one separator vertex each. The piece
containing its prescribed root is the anchor. These definitions construct
the pieces from the old model rather than assuming a decomposition.
-/

set_option autoImplicit false
namespace HadwigerConstant.Wollan
open Graph
open scoped Classical
universe u v
variable {V : Type u} {I : Type v} [Fintype V] [DecidableEq V]
  {G H : SimpleGraph V} {K : SimpleGraph I}

noncomputable def modelBranchVertices (M : MinorModel H K) (i : I) : Finset V :=
  Finset.univ.filter (fun x => x ∈ M.branch i)

@[simp] theorem mem_modelBranchVertices (M : MinorModel H K) (i : I) (x : V) :
    x ∈ modelBranchVertices M i ↔ x ∈ M.branch i := by
  simp [modelBranchVertices]

theorem coe_modelBranchVertices (M : MinorModel H K) (i : I) :
    (modelBranchVertices M i : Set V) = M.branch i := by
  ext x
  exact mem_modelBranchVertices M i x

noncomputable def modelBoundary (M : MinorModel H K) (Z : Finset V) (i : I) : Finset V :=
  modelBranchVertices M i ∩ Z

abbrev ModelTouch (M : MinorModel H K) (Z : Finset V) :=
  {i : I // (modelBoundary M Z i).Nonempty}

abbrev ModelPort (M : MinorModel H K) (Z : Finset V) :=
  (i : ModelTouch M Z) × (modelBoundary M Z i.val)

noncomputable def modelSplit (M : MinorModel H K) (Z : Finset V)
    (hOriginal : ∀ x, x ∉ Z → ∀ y, H.Adj x y → G.Adj x y)
    (i : ModelTouch M Z) :
    BoundarySplitting G (modelBranchVertices M i.val) (modelBoundary M Z i.val) := by
  apply constructBoundarySplitting (Finset.inter_subset_left) i.property
  · rw [coe_modelBranchVertices]
    exact M.connected i.val
  · intro x hx y _ hxy
    have hxZ : x ∉ Z := by
      intro hxZ
      exact (Finset.mem_sdiff.mp hx).2
        (Finset.mem_inter.mpr ⟨(Finset.mem_sdiff.mp hx).1, hxZ⟩)
    exact hOriginal x hxZ y hxy

def modelPortValue (M : MinorModel H K) (Z : Finset V) (p : ModelPort M Z) : V := p.2.val

theorem modelPortValue_mem (M : MinorModel H K) (Z : Finset V) (p : ModelPort M Z) :
    modelPortValue M Z p ∈ Z := (Finset.mem_inter.mp p.2.property).2

theorem modelPortValue_branch (M : MinorModel H K) (Z : Finset V) (p : ModelPort M Z) :
    modelPortValue M Z p ∈ M.branch p.1.val :=
  (mem_modelBranchVertices M p.1.val _).mp (Finset.mem_inter.mp p.2.property).1

/-- Different boundary ports are different original vertices. -/
theorem modelPortValue_injective (M : MinorModel H K) (Z : Finset V) :
    Function.Injective (modelPortValue M Z) := by
  rintro ⟨i, b⟩ ⟨j, c⟩ he
  have hij : i = j := by
    apply Subtype.ext
    by_contra hne
    exact Set.disjoint_left.mp (M.disjoint hne)
      (modelPortValue_branch M Z ⟨i, b⟩) (he.symm ▸ modelPortValue_branch M Z ⟨j, c⟩)
  subst j
  have hbc : b = c := Subtype.ext he
  subst c
  rfl

noncomputable def modelPiece (M : MinorModel H K) (Z : Finset V)
    (hOriginal : ∀ x, x ∉ Z → ∀ y, H.Adj x y → G.Adj x y)
    (p : ModelPort M Z) : Finset V := (modelSplit M Z hOriginal p.1).piece p.2

theorem modelPiece_subset (M : MinorModel H K) (Z : Finset V)
    (hOriginal : ∀ x, x ∉ Z → ∀ y, H.Adj x y → G.Adj x y) (p : ModelPort M Z) :
    (modelPiece M Z hOriginal p : Set V) ⊆ M.branch p.1.val := by
  intro x hx
  exact (mem_modelBranchVertices M p.1.val x).mp
    ((modelSplit M Z hOriginal p.1).inside p.2 hx)

theorem modelPiece_marked (M : MinorModel H K) (Z : Finset V)
    (hOriginal : ∀ x, x ∉ Z → ∀ y, H.Adj x y → G.Adj x y) (p : ModelPort M Z) :
    modelPortValue M Z p ∈ modelPiece M Z hOriginal p :=
  (modelSplit M Z hOriginal p.1).marked p.2

theorem modelPiece_boundary (M : MinorModel H K) (Z : Finset V)
    (hOriginal : ∀ x, x ∉ Z → ∀ y, H.Adj x y → G.Adj x y) (p : ModelPort M Z)
    {x : V} (hx : x ∈ modelPiece M Z hOriginal p) (hxZ : x ∈ Z) :
    x = modelPortValue M Z p := by
  apply (modelSplit M Z hOriginal p.1).boundary p.2 x hx
  exact Finset.mem_inter.mpr ⟨(mem_modelBranchVertices M p.1.val x).mpr
    (modelPiece_subset M Z hOriginal p hx), hxZ⟩

theorem modelPiece_connected (M : MinorModel H K) (Z : Finset V)
    (hOriginal : ∀ x, x ∉ Z → ∀ y, H.Adj x y → G.Adj x y) (p : ModelPort M Z) :
    (G.induce (modelPiece M Z hOriginal p : Set V)).Connected :=
  (modelSplit M Z hOriginal p.1).connected p.2

theorem modelPiece_disjoint (M : MinorModel H K) (Z : Finset V)
    (hOriginal : ∀ x, x ∉ Z → ∀ y, H.Adj x y → G.Adj x y) :
    Pairwise (fun p q : ModelPort M Z =>
      Disjoint (modelPiece M Z hOriginal p) (modelPiece M Z hOriginal q)) := by
  rintro ⟨i, b⟩ ⟨j, c⟩ hne
  by_cases hij : i = j
  · subst j
    exact (modelSplit M Z hOriginal i).disjoint (fun hbc => hne (by cases hbc; rfl))
  · apply Finset.disjoint_left.mpr
    intro x hx hy
    exact Set.disjoint_left.mp (M.disjoint (fun he => hij (Subtype.ext he)))
      (modelPiece_subset M Z hOriginal ⟨i, b⟩ hx)
      (modelPiece_subset M Z hOriginal ⟨j, c⟩ hy)

noncomputable def modelAnchor (M : MinorModel H K) (Z : Finset V)
    (hOriginal : ∀ x, x ∉ Z → ∀ y, H.Adj x y → G.Adj x y)
    (r : I → V) (hr : M.RootedAt r) (i : ModelTouch M Z) : ModelPort M Z :=
  ⟨i, (modelSplit M Z hOriginal i).rootAnchor (r i.val)
    ((mem_modelBranchVertices M i.val _).mpr (hr i.val))⟩

theorem modelAnchor_root (M : MinorModel H K) (Z : Finset V)
    (hOriginal : ∀ x, x ∉ Z → ∀ y, H.Adj x y → G.Adj x y)
    (r : I → V) (hr : M.RootedAt r) (i : ModelTouch M Z) :
    r i.val ∈ modelPiece M Z hOriginal (modelAnchor M Z hOriginal r hr i) :=
  (modelSplit M Z hOriginal i).root_mem_anchor (r i.val)
    ((mem_modelBranchVertices M i.val _).mpr (hr i.val))

theorem modelAnchor_value_of_root_mem (M : MinorModel H K) (Z : Finset V)
    (hOriginal : ∀ x, x ∉ Z → ∀ y, H.Adj x y → G.Adj x y)
    (r : I → V) (hr : M.RootedAt r) (i : ModelTouch M Z) (hi : r i.val ∈ Z) :
    modelPortValue M Z (modelAnchor M Z hOriginal r hr i) = r i.val :=
  (modelPiece_boundary M Z hOriginal _ (modelAnchor_root M Z hOriginal r hr i) hi).symm

end HadwigerConstant.Wollan
