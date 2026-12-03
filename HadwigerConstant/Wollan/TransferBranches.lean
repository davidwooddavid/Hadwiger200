import HadwigerConstant.Wollan.TransferData
import HadwigerConstant.Graph.GroupPorts

/-!
# The reconstructed branches in Wollan's rigid transfer

Blue leaf bundles stay with their old branch. A red leaf bundle goes
to its matched boundary-free branch. Actual far-side target edges join
the blue bundles, and actual old edges join the red bundles.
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

def retainedFor (p : D.Leaf) (i : I) : Prop :=
  (p.val.1.val = i ∧ ∃ j, (p, j) ∈ D.matching.blue) ∨
    ∃ j, (p, j) ∈ D.matching.red ∧ j.val = i

theorem retainedFor_unique (p : D.Leaf) {i j : I}
    (hi : D.retainedFor p i) (hj : D.retainedFor p j) : i = j := by
  rcases hi with ⟨hi, b, hb⟩ | ⟨a, ha, hi⟩ <;>
    rcases hj with ⟨hj, c, hc⟩ | ⟨d, hd, hj⟩
  · exact hi.symm.trans hj
  · have he := D.matching.matching.left_unique (p, b) (Finset.mem_union_right _ hb)
      (p, d) (Finset.mem_union_left _ hd) rfl
    exact (Finset.disjoint_left.mp D.matching.colours_disjoint hd (he ▸ hb)).elim
  · have he := D.matching.matching.left_unique (p, a) (Finset.mem_union_left _ ha)
      (p, c) (Finset.mem_union_right _ hc) rfl
    exact (Finset.disjoint_left.mp D.matching.colours_disjoint ha (he.symm ▸ hc)).elim
  · have he := D.matching.matching.left_unique (p, a) (Finset.mem_union_left _ ha)
      (p, d) (Finset.mem_union_left _ hd) rfl
    have had : a = d := congrArg Prod.snd he
    exact hi.symm.trans ((congrArg Subtype.val had).trans hj)

noncomputable def transferredBranch (i : I) : Set V :=
  D.base i ∪ {x | ∃ p : D.Leaf, D.retainedFor p i ∧ x ∈ D.bundle p.val}

theorem base_subset_transferred (i : I) : D.base i ⊆ D.transferredBranch i :=
  Set.subset_union_left

theorem bundle_subset_transferred (p : D.Leaf) {i : I} (hp : D.retainedFor p i) :
    D.bundle p.val ⊆ D.transferredBranch i := fun _ hx => Or.inr ⟨p, hp, hx⟩

/-- A retained blue or red bundle has an original graph edge to its
destination base. The blue edge comes from the actual far-side model. -/
theorem retained_bundle_edge (p : D.Leaf) {i : I} (hp : D.retainedFor p i) :
    ∃ x ∈ D.bundle p.val, ∃ y ∈ D.base i, G.Adj x y := by
  rcases hp with ⟨hi, j, he⟩ | ⟨j, he, hi⟩
  · subst i
    have hrel := (D.matching.allowed (p, j) (Finset.mem_union_right _ he)).2.2
    have hFarEdge : (F.comap D.label).Adj
        (portAt D.old D.separator (D.anchor p.val.1)) (portAt D.old D.separator p.val) := by
      change F.Adj _ _
      rw [D.anchor_target_label p.val.1, D.matched_label (p, j) (Finset.mem_union_right _ he)]
      exact hrel.1
    obtain ⟨a, ha, b, hb, hab⟩ := D.far.adjacent _ _ hFarEdge
    refine ⟨b, Or.inr hb, a, ?_, hab.symm⟩
    rw [D.base_touch p.val.1]
    exact Or.inr ha
  · subst i
    have hrel := (D.matching.allowed (p, j) (Finset.mem_union_left _ he)).2.2
    obtain ⟨a, ha, b, hb, hab⟩ := hrel.2
    refine ⟨a, Or.inl ha, b, ?_, hab⟩
    rw [D.base_free j]
    exact hb

theorem transferredBranch_connected (i : I) :
    (G.induce (D.transferredBranch i)).Connected := by
  apply connected_with_attached_sets (D.base i) _ (D.base_connected i)
  intro x hx
  obtain ⟨p, hp, hxp⟩ := hx
  obtain ⟨a, ha, b, hb, hab⟩ := D.retained_bundle_edge p hp
  exact ⟨D.bundle p.val, (fun y hy => ⟨p, hp, hy⟩), D.bundle_connected p.val,
    hxp, a, ha, b, hb, hab⟩

theorem transferredBranch_root (i : I) : r i ∈ D.transferredBranch i :=
  D.base_subset_transferred i (D.root_mem_base i)

theorem transferredBranch_disjoint :
    Pairwise (fun i j : I => Disjoint (D.transferredBranch i) (D.transferredBranch j)) := by
  intro i j hij
  apply Set.disjoint_left.mpr
  intro x hx hy
  rcases hx with hx | ⟨p, hp, hxp⟩ <;> rcases hy with hy | ⟨q, hq, hxq⟩
  · exact Set.disjoint_left.mp (D.base_disjoint hij) hx hy
  · exact Set.disjoint_left.mp (D.base_leaf_disjoint i q) hx hxq
  · exact Set.disjoint_left.mp (D.base_leaf_disjoint j p) hy hxp
  · by_cases hpq : p = q
    · subst q
      exact hij (D.retainedFor_unique p hp hq)
    · exact Set.disjoint_left.mp (D.bundle_disjoint (fun he => hpq (Subtype.ext he))) hxp hxq

end HadwigerConstant.Wollan.RigidTransferData
