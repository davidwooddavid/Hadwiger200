import HadwigerConstant.Wollan.BoundaryPartition

/-!
# The complete actual branch splitting at a separator

This packages the constructed boundary pieces for Wollan Lemma3.2.
The chosen root anchor is the unique piece containing the old root.
No branch-decomposition certificate is assumed in the existence theorem.
-/

set_option autoImplicit false
namespace HadwigerConstant.Wollan
open Graph ReedSeymour
open scoped Classical
universe u
variable {V : Type u} [Fintype V] [DecidableEq V] {G H : SimpleGraph V}
  {S B : Finset V}

structure BoundarySplitting (G : SimpleGraph V) (S B : Finset V) where
  piece : B → Finset V
  inside : ∀ b, piece b ⊆ S
  disjoint : Pairwise (fun b c => Disjoint (piece b) (piece c))
  covers : ∀ v ∈ S, ∃ b, v ∈ piece b
  marked : ∀ b, b.val ∈ piece b
  boundary : ∀ b v, v ∈ piece b → v ∈ B → v = b.val
  connected : ∀ b, (G.induce (piece b : Set V)).Connected

noncomputable def constructBoundarySplitting (hBS : B ⊆ S) (hB : B.Nonempty)
    (hS : (H.induce (S : Set V)).Connected)
    (hOriginal : ∀ x ∈ S \ B, ∀ y ∈ S, H.Adj x y → G.Adj x y) :
    BoundarySplitting G S B := by
  let Q := inducedComponentPartition G (S \ B)
  let owner := componentBoundaryOwner hBS hB hS hOriginal
  exact
    { piece := boundaryPiece Q owner
      inside := boundaryPiece_subset hBS Q owner
      disjoint := boundaryPiece_disjoint Q owner
      covers := fun _ hv => boundaryPiece_cover Q owner hv
      marked := fun b => (mem_boundaryPiece Q owner b b.val).mpr (Or.inl rfl)
      boundary := fun b _ hv hb => boundaryPiece_boundary Q owner b hv hb
      connected := boundaryPiece_connected Q owner
        (inducedComponentPartition_connected G (S \ B))
        (componentBoundaryOwner_edge hBS hB hS hOriginal) }

namespace BoundarySplitting

noncomputable def rootAnchor (P : BoundarySplitting G S B) (r : V) (hr : r ∈ S) : B :=
  (P.covers r hr).choose

theorem root_mem_anchor (P : BoundarySplitting G S B) (r : V) (hr : r ∈ S) :
    r ∈ P.piece (P.rootAnchor r hr) := (P.covers r hr).choose_spec

theorem root_anchor_unique (P : BoundarySplitting G S B) (r : V) (hr : r ∈ S)
    (b : B) (hb : r ∈ P.piece b) : b = P.rootAnchor r hr := by
  by_contra hne
  exact Finset.disjoint_left.mp (P.disjoint hne) hb (P.root_mem_anchor r hr)

/-- A root already in the separator anchors at itself. -/
theorem rootAnchor_eq_of_boundary (P : BoundarySplitting G S B)
    (r : V) (hr : r ∈ S) (hrB : r ∈ B) : (P.rootAnchor r hr).val = r :=
  (P.boundary _ r (P.root_mem_anchor r hr) hrB).symm

end BoundarySplitting
end HadwigerConstant.Wollan
