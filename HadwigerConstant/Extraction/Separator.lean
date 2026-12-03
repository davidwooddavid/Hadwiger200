import HadwigerConstant.Graph.VertexConnectivity
import Mathlib

/-!
# The small-separator step in extraction

The nonconnected case of paper Lemma `del:template` (7.1) splits an
induced vertex set into two nonempty anticomplete sides and a separator
of size below k. This file obtains that split from the paper's vertex
deletion definition, with the cardinal inequalities needed for induction.
-/

set_option autoImplicit false

namespace HadwigerConstant.Extraction

open Graph

universe u
variable {V : Type u} [DecidableEq V] {G : SimpleGraph V}

/-- The three disjoint vertex sets used in the separator case of7.1. -/
structure VertexSplit (G : SimpleGraph V) (U : Finset V) where
  left : Finset V
  right : Finset V
  cut : Finset V
  cover : (left ∪ right) ∪ cut = U
  disjoint_lr : Disjoint left right
  disjoint_lc : Disjoint left cut
  disjoint_rc : Disjoint right cut
  left_nonempty : left.Nonempty
  right_nonempty : right.Nonempty
  no_cross : ∀ x ∈ left, ∀ y ∈ right, ¬ G.Adj x y

/-- A disconnected nonempty finite graph has two nonempty anticomplete
sides. The first side is exactly the vertices reachable from one vertex. -/
theorem disconnected_sides {W : Type u} [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) [Nonempty W] (h : ¬ H.Connected) :
    ∃ L R : Finset W, L ∪ R = Finset.univ ∧ Disjoint L R ∧
      L.Nonempty ∧ R.Nonempty ∧ ∀ x ∈ L, ∀ y ∈ R, ¬ H.Adj x y := by
  classical
  let w : W := Classical.choice inferInstance
  have hnot : ¬ ∀ v, H.Reachable w v := by
    intro hall
    exact h ((H.connected_iff_exists_forall_reachable).mpr ⟨w, hall⟩)
  obtain ⟨v, hv⟩ := not_forall.mp hnot
  let L := Finset.univ.filter (H.Reachable w)
  let R := Finset.univ \ L
  refine ⟨L, R, ?_, Finset.disjoint_sdiff, ?_, ?_, ?_⟩
  · exact Finset.union_sdiff_of_subset (Finset.subset_univ L)
  · exact ⟨w, by simp [L]⟩
  · exact ⟨v, by simp [R, L, hv]⟩
  · intro x hx y hy hxy
    have hrx : H.Reachable w x := (Finset.mem_filter.mp hx).2
    have hry : ¬ H.Reachable w y := by simpa [R, L] using hy
    exact hry (hrx.trans hxy.reachable)

/-- Failure of k-connectivity above order k supplies the exact separator
used in the induction in paper7.1. -/
theorem exists_vertexSplit (U : Finset V) (k : ℕ)
    (horder : k < U.card)
    (hnot : ¬ VertexConnected (G.induce (U : Set V)) k) :
    ∃ S : VertexSplit G U, S.cut.card < k := by
  classical
  have horder' : k < Fintype.card (U : Set V) := by simpa using horder
  have hfail : ∃ Z : Finset (U : Set V), Z.card < k ∧
      ¬ ((G.induce (U : Set V)).induce {x | x ∉ Z}).Connected := by
    by_contra hn
    push Not at hn
    exact hnot ⟨horder', hn⟩
  obtain ⟨Z, hZ, hdisc⟩ := hfail
  let W := {x : (U : Set V) // x ∉ Z}
  let H : SimpleGraph W := (G.induce (U : Set V)).induce {x | x ∉ Z}
  haveI : Nonempty W := by
    have hsmall : Z.card < (Finset.univ : Finset (U : Set V)).card := by
      simpa using lt_trans hZ horder'
    obtain ⟨x, _, hx⟩ := Finset.exists_mem_notMem_of_card_lt_card hsmall
    exact ⟨⟨x, hx⟩⟩
  obtain ⟨L, R, hcover, hLR, hL, hR, hcross⟩ := disconnected_sides H hdisc
  let e : W ↪ V := ⟨fun x => x.val.val, fun x y h =>
    Subtype.ext (Subtype.ext h)⟩
  let z : (U : Set V) ↪ V := Function.Embedding.subtype _
  let left := L.map e
  let right := R.map e
  let cut := Z.map z
  have hleft (x : V) : x ∈ left ↔ ∃ w ∈ L, w.val.val = x := by simp [left, e]
  have hright (x : V) : x ∈ right ↔ ∃ w ∈ R, w.val.val = x := by simp [right, e]
  have hcut (x : V) : x ∈ cut ↔ ∃ w ∈ Z, w.val = x := by simp [cut, z]
  have hlU : left ⊆ U := by
    intro x hx
    obtain ⟨w, _, rfl⟩ := (hleft x).mp hx
    exact w.val.property
  have hrU : right ⊆ U := by
    intro x hx
    obtain ⟨w, _, rfl⟩ := (hright x).mp hx
    exact w.val.property
  have hcU : cut ⊆ U := by
    intro x hx
    obtain ⟨w, _, rfl⟩ := (hcut x).mp hx
    exact w.property
  refine ⟨{
    left := left
    right := right
    cut := cut
    cover := ?_
    disjoint_lr := ?_
    disjoint_lc := ?_
    disjoint_rc := ?_
    left_nonempty := hL.map
    right_nonempty := hR.map
    no_cross := ?_ }, ?_⟩
  · apply Finset.Subset.antisymm
    · exact Finset.union_subset (Finset.union_subset hlU hrU) hcU
    · intro x hx
      let xu : (U : Set V) := ⟨x, hx⟩
      by_cases hxZ : xu ∈ Z
      · exact Finset.mem_union_right _ ((hcut x).mpr ⟨xu, hxZ, rfl⟩)
      · let w : W := ⟨xu, hxZ⟩
        have hw : w ∈ L ∪ R := by rw [hcover]; exact Finset.mem_univ _
        rcases Finset.mem_union.mp hw with hwL | hwR
        · exact Finset.mem_union_left _ (Finset.mem_union_left _
            ((hleft x).mpr ⟨w, hwL, rfl⟩))
        · exact Finset.mem_union_left _ (Finset.mem_union_right _
            ((hright x).mpr ⟨w, hwR, rfl⟩))
  · exact Finset.disjoint_map e |>.mpr hLR
  · apply Finset.disjoint_left.mpr
    intro x hxl hxc
    obtain ⟨w, _, rfl⟩ := (hleft x).mp hxl
    obtain ⟨q, hq, heq⟩ := (hcut w.val.val).mp hxc
    have hqw : q = w.val := Subtype.ext heq
    exact w.property (hqw ▸ hq)
  · apply Finset.disjoint_left.mpr
    intro x hxr hxc
    obtain ⟨w, _, rfl⟩ := (hright x).mp hxr
    obtain ⟨q, hq, heq⟩ := (hcut w.val.val).mp hxc
    have hqw : q = w.val := Subtype.ext heq
    exact w.property (hqw ▸ hq)
  · intro x hx y hy hxy
    obtain ⟨w, hw, rfl⟩ := (hleft x).mp hx
    obtain ⟨v, hv, rfl⟩ := (hright y).mp hy
    exact hcross w hw v hv hxy
  · simpa [cut] using hZ

namespace VertexSplit

/-- The three disjoint cardinalities add to the original order. -/
theorem card_sum {U : Finset V} (S : VertexSplit G U) :
    S.left.card + S.right.card + S.cut.card = U.card := by
  calc
    S.left.card + S.right.card + S.cut.card = ((S.left ∪ S.right) ∪ S.cut).card := by
      rw [Finset.card_union_of_disjoint
        (Finset.disjoint_union_left.mpr ⟨S.disjoint_lc, S.disjoint_rc⟩),
        Finset.card_union_of_disjoint S.disjoint_lr]
    _ = U.card := congrArg Finset.card S.cover

/-- Both induced graphs used recursively have smaller order. -/
theorem side_card_lt {U : Finset V} (S : VertexSplit G U) :
    (S.left ∪ S.cut).card < U.card ∧ (S.right ∪ S.cut).card < U.card := by
  rw [Finset.card_union_of_disjoint S.disjoint_lc,
    Finset.card_union_of_disjoint S.disjoint_rc]
  have hs := S.card_sum
  have hl := S.left_nonempty.card_pos
  have hr := S.right_nonempty.card_pos
  omega

end VertexSplit
end HadwigerConstant.Extraction
