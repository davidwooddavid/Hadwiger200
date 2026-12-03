import HadwigerConstant.Wollan.BoundaryLabelling
import HadwigerConstant.Wollan.BoundaryBundles
import HadwigerConstant.Wollan.NeighbourCover

/-!
# The actual data in Wollan's separator transfer

The old model, constructed boundary pieces, two-coloured matching and
far rooted model are recorded together here. The later existence theorem
constructs these data from the two side-model hypotheses.
-/

set_option autoImplicit false
namespace HadwigerConstant.Wollan
open Graph
open scoped Classical
universe u v w
variable {V : Type u} {I : Type v} {W : Type w}
  [Fintype V] [DecidableEq V] [Fintype I] [DecidableEq I]

def transferRelation {G H : SimpleGraph V} {K : SimpleGraph I}
    (M : MinorModel H K) (Z : Finset V)
    (hOriginal : ∀ x, x ∉ Z → ∀ y, H.Adj x y → G.Adj x y)
    (r : I → V) (hr : M.RootedAt r)
    (p : ModelLeaf M Z hOriginal r hr) (j : ModelFree M Z) : Prop :=
  K.Adj p.val.1.val j.val ∧ ∃ x ∈ modelPiece M Z hOriginal p.val,
    ∃ y ∈ M.branch j.val, G.Adj x y

structure RigidTransferData (G H : SimpleGraph V) (F : SimpleGraph W)
    (r : I → V) (pi : I ↪ W) where
  nearSide : Finset V
  farSide : Finset V
  separator : Finset V
  separator_eq : separator = nearSide ∩ farSide
  original : ∀ x, x ∉ separator → ∀ y, H.Adj x y → G.Adj x y
  old : MinorModel H (F.comap pi)
  old_roots : old.RootedAt r
  old_within : ∀ i, old.branch i ⊆ (nearSide : Set V)
  matching : NeighbourCoverMatching (transferRelation old separator original r old_roots)
    Finset.univ Finset.univ
  label : separator ↪ W
  anchor_label : ∀ i : ModelTouch old separator,
    label (portAt old separator (modelAnchor old separator original r old_roots i)) = pi i.val
  matched_label : ∀ e ∈ matching.red ∪ matching.blue,
    label (portAt old separator e.1.val) = pi e.2.val
  far : MinorModel G (F.comap label)
  far_roots : far.RootedAt Subtype.val
  far_within : ∀ z, far.branch z ⊆ (farSide : Set V)

namespace RigidTransferData
variable {G H : SimpleGraph V} {F : SimpleGraph W} {r : I → V} {pi : I ↪ W}
  (D : RigidTransferData G H F r pi)

abbrev Port := ModelPort D.old D.separator
abbrev Leaf := ModelLeaf D.old D.separator D.original r D.old_roots
abbrev Free := ModelFree D.old D.separator
abbrev Touch := ModelTouch D.old D.separator

noncomputable def bundle (p : D.Port) : Set V :=
  boundaryBundle D.old D.separator D.original D.far p

theorem bundle_connected (p : D.Port) : (G.induce (D.bundle p)).Connected :=
  boundaryBundle_connected D.old D.separator D.original D.far D.far_roots p

theorem bundle_disjoint : Pairwise (fun p q : D.Port => Disjoint (D.bundle p) (D.bundle q)) :=
  boundaryBundle_disjoint D.old D.separator D.nearSide D.farSide D.separator_eq
    D.old_within D.original D.far D.far_roots D.far_within

theorem free_bundle_disjoint (i : D.Free) (p : D.Port) :
    Disjoint (D.old.branch i.val) (D.bundle p) :=
  modelFree_bundle_disjoint D.old D.separator D.nearSide D.farSide D.separator_eq
    D.old_within D.original D.far D.far_within i p

noncomputable def anchor (i : D.Touch) : D.Port :=
  modelAnchor D.old D.separator D.original r D.old_roots i

theorem anchor_target_label (i : D.Touch) :
    D.label (portAt D.old D.separator (D.anchor i)) = pi i.val := D.anchor_label i

noncomputable def base (i : I) : Set V :=
  if hi : (modelBoundary D.old D.separator i).Nonempty
    then D.bundle (D.anchor ⟨i, hi⟩) else D.old.branch i

theorem base_touch (i : D.Touch) : D.base i.val = D.bundle (D.anchor i) := by
  simp only [base, dif_pos i.property]

theorem base_free (i : D.Free) : D.base i.val = D.old.branch i.val := by
  simp only [base, dif_neg i.property]

theorem base_connected (i : I) : (G.induce (D.base i)).Connected := by
  by_cases hi : (modelBoundary D.old D.separator i).Nonempty
  · rw [D.base_touch ⟨i, hi⟩]
    exact D.bundle_connected _
  · rw [D.base_free ⟨i, hi⟩]
    exact modelFree_connected D.old D.separator D.original ⟨i, hi⟩

theorem root_mem_base (i : I) : r i ∈ D.base i := by
  by_cases hi : (modelBoundary D.old D.separator i).Nonempty
  · rw [D.base_touch ⟨i, hi⟩]
    exact Or.inl (modelAnchor_root D.old D.separator D.original r D.old_roots ⟨i, hi⟩)
  · rw [D.base_free ⟨i, hi⟩]
    exact D.old_roots i

theorem base_disjoint : Pairwise (fun i j : I => Disjoint (D.base i) (D.base j)) := by
  intro i j hij
  by_cases hi : (modelBoundary D.old D.separator i).Nonempty <;>
    by_cases hj : (modelBoundary D.old D.separator j).Nonempty
  · rw [D.base_touch ⟨i, hi⟩, D.base_touch ⟨j, hj⟩]
    exact D.bundle_disjoint (fun he => hij (congrArg (fun p : D.Port => p.1.val) he))
  · rw [D.base_touch ⟨i, hi⟩, D.base_free ⟨j, hj⟩]
    exact (D.free_bundle_disjoint ⟨j, hj⟩ _).symm
  · rw [D.base_free ⟨i, hi⟩, D.base_touch ⟨j, hj⟩]
    exact D.free_bundle_disjoint ⟨i, hi⟩ _
  · rw [D.base_free ⟨i, hi⟩, D.base_free ⟨j, hj⟩]
    exact D.old.disjoint hij

theorem base_leaf_disjoint (i : I) (p : D.Leaf) : Disjoint (D.base i) (D.bundle p.val) := by
  by_cases hi : (modelBoundary D.old D.separator i).Nonempty
  · rw [D.base_touch ⟨i, hi⟩]
    exact D.bundle_disjoint (modelLeaf_ne_anchor D.old D.separator D.original r D.old_roots p ⟨i, hi⟩).symm
  · rw [D.base_free ⟨i, hi⟩]
    exact D.free_bundle_disjoint ⟨i, hi⟩ p.val

end RigidTransferData
end HadwigerConstant.Wollan
