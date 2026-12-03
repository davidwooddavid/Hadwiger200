import HadwigerConstant.Wollan.TransferBranches

/-!
# Restoring every required target edge in the rigid transfer

Edges between two boundary-touching branches come from far anchors.
Edges between two boundary-free branches are unchanged. For a mixed
edge, the source red-cover/blue-match alternatives restore the edge.
-/

set_option autoImplicit false
namespace HadwigerConstant.Wollan.RigidTransferData
open Graph
open scoped Classical
universe u v w
variable {V : Type u} {I : Type v} {W : Type w}
  [Fintype V] [DecidableEq V] [Fintype I] [DecidableEq I]
  {G H : SimpleGraph V} {F : SimpleGraph W} {r : I → V} {pi : I ↪ W}
  (D : RigidTransferData G H F r pi)

theorem anchor_far_subset (i : D.Touch) :
    D.far.branch (portAt D.old D.separator (D.anchor i)) ⊆ D.transferredBranch i.val := by
  intro x hx
  apply D.base_subset_transferred i.val
  rw [D.base_touch i]
  exact Or.inr hx

theorem touch_touch_adjacency (i j : D.Touch) (hij : (F.comap pi).Adj i.val j.val) :
    ∃ x ∈ D.transferredBranch i.val, ∃ y ∈ D.transferredBranch j.val, G.Adj x y := by
  have hFar : (F.comap D.label).Adj
      (portAt D.old D.separator (D.anchor i)) (portAt D.old D.separator (D.anchor j)) := by
    change F.Adj _ _
    rw [D.anchor_target_label i, D.anchor_target_label j]
    exact hij
  obtain ⟨x, hx, y, hy, hxy⟩ := D.far.adjacent _ _ hFar
  exact ⟨x, D.anchor_far_subset i hx, y, D.anchor_far_subset j hy, hxy⟩

theorem free_free_adjacency (i j : D.Free) (hij : (F.comap pi).Adj i.val j.val) :
    ∃ x ∈ D.transferredBranch i.val, ∃ y ∈ D.transferredBranch j.val, G.Adj x y := by
  obtain ⟨x, hx, y, hy, hxy⟩ := D.old.adjacent _ _ hij
  refine ⟨x, D.base_subset_transferred i.val ?_, y, D.base_subset_transferred j.val ?_,
    D.original x (modelFree_avoids D.old D.separator i hx) y hxy⟩
  · rw [D.base_free i]
    exact hx
  · rw [D.base_free j]
    exact hy

theorem touch_free_adjacency (i : D.Touch) (j : D.Free)
    (hij : (F.comap pi).Adj i.val j.val) :
    ∃ x ∈ D.transferredBranch i.val, ∃ y ∈ D.transferredBranch j.val, G.Adj x y := by
  obtain ⟨x, hx, y, hy, hxyH⟩ := D.old.adjacent _ _ hij
  have hxy : G.Adj x y :=
    (D.original y (modelFree_avoids D.old D.separator j hy) x hxyH.symm).symm
  have hyBase : y ∈ D.transferredBranch j.val := by
    apply D.base_subset_transferred j.val
    rw [D.base_free j]
    exact hy
  obtain ⟨p, hpi, hxp⟩ := modelPiece_cover D.old D.separator D.original i hx
  by_cases hp : p = D.anchor i
  · refine ⟨x, D.base_subset_transferred i.val ?_, y, hyBase, hxy⟩
    rw [D.base_touch i]
    exact Or.inl (hp ▸ hxp)
  · have hLeaf : p ≠ D.anchor p.1 := by
      intro he
      exact hp (he.trans (congrArg D.anchor hpi))
    let leaf : D.Leaf := ⟨p, hLeaf⟩
    have hrel : transferRelation D.old D.separator D.original r D.old_roots leaf j := by
      constructor
      · change (F.comap pi).Adj p.1.val j.val
        rw [hpi]
        exact hij
      · exact ⟨x, hxp, y, hy, hxy⟩
    rcases D.matching.covers leaf (Finset.mem_univ _) with hRed | ⟨b, hBlue⟩
    · obtain ⟨q, hq⟩ := hRed j (Finset.mem_univ _) hrel
      have hFar : (F.comap D.label).Adj (portAt D.old D.separator (D.anchor i))
          (portAt D.old D.separator q.val) := by
        change F.Adj _ _
        rw [D.anchor_target_label i, D.matched_label (q, j) (Finset.mem_union_left _ hq)]
        exact hij
      obtain ⟨a, ha, b, hb, hab⟩ := D.far.adjacent _ _ hFar
      exact ⟨a, D.anchor_far_subset i ha, b,
        D.bundle_subset_transferred q (Or.inr ⟨j, hq, rfl⟩) (Or.inr hb), hab⟩
    · have hRet : D.retainedFor leaf i.val :=
        Or.inl ⟨congrArg Subtype.val hpi, b, hBlue⟩
      exact ⟨x, D.bundle_subset_transferred leaf hRet (Or.inl hxp), y, hyBase, hxy⟩

theorem transferredBranch_adjacency (i j : I) (hij : (F.comap pi).Adj i j) :
    ∃ x ∈ D.transferredBranch i, ∃ y ∈ D.transferredBranch j, G.Adj x y := by
  by_cases hi : (modelBoundary D.old D.separator i).Nonempty <;>
    by_cases hj : (modelBoundary D.old D.separator j).Nonempty
  · exact D.touch_touch_adjacency ⟨i, hi⟩ ⟨j, hj⟩ hij
  · exact D.touch_free_adjacency ⟨i, hi⟩ ⟨j, hj⟩ hij
  · obtain ⟨x, hx, y, hy, hxy⟩ := D.touch_free_adjacency ⟨j, hj⟩ ⟨i, hi⟩ hij.symm
    exact ⟨y, hy, x, hx, hxy.symm⟩
  · exact D.free_free_adjacency ⟨i, hi⟩ ⟨j, hj⟩ hij

/-- The complete reconstructed model, using actual connected disjoint
branch unions and every original root r(i). -/
noncomputable def toModel : MinorModel G (F.comap pi) where
  branch := D.transferredBranch
  connected := D.transferredBranch_connected
  disjoint := D.transferredBranch_disjoint
  adjacent := D.transferredBranch_adjacency

theorem toModel_rooted : D.toModel.RootedAt r := D.transferredBranch_root

end HadwigerConstant.Wollan.RigidTransferData
