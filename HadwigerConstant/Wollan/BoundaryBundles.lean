import HadwigerConstant.Wollan.ModelBoundaryCover
import HadwigerConstant.Graph.ConnectedUnions

/-!
# Joining each actual boundary piece to its far-side branch

In Wollan Lemma3.2 a retained leaf and the far model branch rooted at
its separator vertex form one connected bundle. Different bundles are
disjoint. Old branches missing the separator avoid every bundle.
-/

set_option autoImplicit false
namespace HadwigerConstant.Wollan
open Graph
open scoped Classical
universe u v
variable {V : Type u} {I : Type v} [Fintype V] [DecidableEq V]
  {G H : SimpleGraph V} {K : SimpleGraph I}

def portAt (M : MinorModel H K) (Z : Finset V) (p : ModelPort M Z) : Z :=
  ⟨modelPortValue M Z p, modelPortValue_mem M Z p⟩

theorem portAt_injective (M : MinorModel H K) (Z : Finset V) :
    Function.Injective (portAt M Z) := by
  intro p q he
  exact modelPortValue_injective M Z (congrArg Subtype.val he)

theorem rooted_boundary_unique {Z : Finset V} {L : SimpleGraph Z}
    (U : MinorModel G L) (hr : U.RootedAt Subtype.val) (z : Z)
    {x : V} (hx : x ∈ U.branch z) (hxZ : x ∈ Z) : x = z.val := by
  by_contra hne
  have hzx : z ≠ (⟨x, hxZ⟩ : Z) := fun he => hne (congrArg Subtype.val he).symm
  exact Set.disjoint_left.mp (U.disjoint hzx) hx (hr ⟨x, hxZ⟩)

noncomputable def boundaryBundle (M : MinorModel H K) (Z : Finset V)
    (hOriginal : ∀ x, x ∉ Z → ∀ y, H.Adj x y → G.Adj x y)
    {L : SimpleGraph Z} (U : MinorModel G L) (p : ModelPort M Z) : Set V :=
  (modelPiece M Z hOriginal p : Set V) ∪ U.branch (portAt M Z p)

theorem boundaryBundle_connected (M : MinorModel H K) (Z : Finset V)
    (hOriginal : ∀ x, x ∉ Z → ∀ y, H.Adj x y → G.Adj x y)
    {L : SimpleGraph Z} (U : MinorModel G L) (hr : U.RootedAt Subtype.val)
    (p : ModelPort M Z) : (G.induce (boundaryBundle M Z hOriginal U p)).Connected := by
  exact SimpleGraph.induce_union_connected (modelPiece_connected M Z hOriginal p).preconnected
    (U.connected (portAt M Z p)).preconnected
    ⟨modelPortValue M Z p, modelPiece_marked M Z hOriginal p, hr (portAt M Z p)⟩

theorem near_piece_far_intersection (M : MinorModel H K) (Z A B : Finset V)
    (hZ : Z = A ∩ B) (hNear : ∀ i, M.branch i ⊆ (A : Set V))
    (hOriginal : ∀ x, x ∉ Z → ∀ y, H.Adj x y → G.Adj x y)
    {L : SimpleGraph Z} (U : MinorModel G L) (hr : U.RootedAt Subtype.val)
    (hFar : ∀ z, U.branch z ⊆ (B : Set V))
    (p : ModelPort M Z) (z : Z) {x : V}
    (hx : x ∈ modelPiece M Z hOriginal p) (hy : x ∈ U.branch z) :
    modelPortValue M Z p = z.val := by
  have hxZ : x ∈ Z := by
    rw [hZ]
    exact Finset.mem_inter.mpr ⟨hNear p.1.val (modelPiece_subset M Z hOriginal p hx), hFar z hy⟩
  exact (modelPiece_boundary M Z hOriginal p hx hxZ).symm.trans
    (rooted_boundary_unique U hr z hy hxZ)

theorem boundaryBundle_disjoint (M : MinorModel H K) (Z A B : Finset V)
    (hZ : Z = A ∩ B) (hNear : ∀ i, M.branch i ⊆ (A : Set V))
    (hOriginal : ∀ x, x ∉ Z → ∀ y, H.Adj x y → G.Adj x y)
    {L : SimpleGraph Z} (U : MinorModel G L) (hr : U.RootedAt Subtype.val)
    (hFar : ∀ z, U.branch z ⊆ (B : Set V)) :
    Pairwise (fun p q : ModelPort M Z =>
      Disjoint (boundaryBundle M Z hOriginal U p) (boundaryBundle M Z hOriginal U q)) := by
  intro p q hpq
  apply Set.disjoint_left.mpr
  intro x hx hy
  rcases hx with hx | hx <;> rcases hy with hy | hy
  · exact Finset.disjoint_left.mp (modelPiece_disjoint M Z hOriginal hpq) hx hy
  · exact hpq (modelPortValue_injective M Z
      (near_piece_far_intersection M Z A B hZ hNear hOriginal U hr hFar p (portAt M Z q) hx hy))
  · exact hpq (modelPortValue_injective M Z
      (near_piece_far_intersection M Z A B hZ hNear hOriginal U hr hFar q (portAt M Z p) hy hx).symm)
  · exact Set.disjoint_left.mp (U.disjoint (fun he => hpq (portAt_injective M Z he))) hx hy

theorem modelFree_bundle_disjoint (M : MinorModel H K) (Z A B : Finset V)
    (hZ : Z = A ∩ B) (hNear : ∀ i, M.branch i ⊆ (A : Set V))
    (hOriginal : ∀ x, x ∉ Z → ∀ y, H.Adj x y → G.Adj x y)
    {L : SimpleGraph Z} (U : MinorModel G L) (hFar : ∀ z, U.branch z ⊆ (B : Set V))
    (i : ModelFree M Z) (p : ModelPort M Z) :
    Disjoint (M.branch i.val) (boundaryBundle M Z hOriginal U p) := by
  apply Set.disjoint_left.mpr
  intro x hx hy
  rcases hy with hy | hy
  · have hne : i.val ≠ p.1.val := by
      intro he
      exact i.property (he.symm ▸ p.1.property)
    exact Set.disjoint_left.mp (M.disjoint hne) hx (modelPiece_subset M Z hOriginal p hy)
  · apply modelFree_avoids M Z i hx
    rw [hZ]
    exact Finset.mem_inter.mpr ⟨hNear i.val hx, hFar (portAt M Z p) hy⟩

end HadwigerConstant.Wollan
