import HadwigerConstant.Graph.VertexConnectivity

/-!
# Separations and vertex connectivity

This file implements the Section 3.1 separation convention. The key interface
for the massed-pair arguments is that a nontrivial separation in a
`k`-connected graph has order at least `k`. The proof uses the deletion
predicate and tracks the side of each vertex along a walk.
-/

set_option autoImplicit false

namespace HadwigerConstant.Graph

universe u
variable {V : Type u} [Fintype V] [DecidableEq V] {G : SimpleGraph V}

/-- Section 3.1: the two sides cover the vertices and no edge crosses the separator. -/
structure Separation (G : SimpleGraph V) where
  left : Finset V
  right : Finset V
  cover : left ∪ right = Finset.univ
  no_cross : ∀ x ∈ left, x ∉ right → ∀ y ∈ right, y ∉ left → ¬ G.Adj x y

namespace Separation

variable (S : Separation G)

/-- The separator in Section 3.1. -/
def separator : Finset V := S.left ∩ S.right

/-- The order counts separator vertices. -/
def order : ℕ := S.separator.card

/-- Both sides have a vertex outside the separator. -/
def Nontrivial : Prop := (S.left \ S.right).Nonempty ∧ (S.right \ S.left).Nonempty

/-- Reverse the sides of a separation without changing its graph. -/
def flip : Separation G where
  left := S.right
  right := S.left
  cover := by simpa [Finset.union_comm] using S.cover
  no_cross := by
    intro x hx hxr y hy hyl hxy
    exact S.no_cross y hy hyl x hx hxr hxy.symm

@[simp] lemma order_flip : S.flip.order = S.order := by
  simp [order, separator, flip, Finset.inter_comm]

lemma mem_left_or_right (x : V) : x ∈ S.left ∨ x ∈ S.right := by
  have h : x ∈ S.left ∪ S.right := by rw [S.cover]; exact Finset.mem_univ x
  exact Finset.mem_union.mp h

/-- Outside the separator an edge has both endpoints on the same side. -/
lemma edge_same_side {x y : {v | v ∉ S.separator}}
    (hxy : (G.induce {v | v ∉ S.separator}).Adj x y) :
    x.val ∈ S.left ↔ y.val ∈ S.left := by
  have step : ∀ a b : {v | v ∉ S.separator},
      G.Adj a.val b.val → a.val ∈ S.left → b.val ∈ S.left := by
    intro a b hab ha
    by_contra hb
    have har : a.val ∉ S.right := by
      intro har
      exact a.property (Finset.mem_inter.mpr ⟨ha, har⟩)
    have hbr : b.val ∈ S.right := (S.mem_left_or_right b.val).resolve_left hb
    exact S.no_cross a.val ha har b.val hbr hb hab
  exact ⟨step x y hxy, step y x hxy.symm⟩

/-- The side cannot change along a walk avoiding the separator. -/
lemma walk_same_side {x y : {v | v ∉ S.separator}}
    (p : (G.induce {v | v ∉ S.separator}).Walk x y) :
    x.val ∈ S.left ↔ y.val ∈ S.left := by
  induction p with
  | nil => rfl
  | cons h p ih => exact (S.edge_same_side h).trans ih

/-- The separation order lower bound used by the paper's connectivity arguments. -/
theorem order_ge_of_vertexConnected {k : ℕ} (hG : VertexConnected G k)
    (hS : S.Nontrivial) : k ≤ S.order := by
  by_contra hsmall
  have horder : S.separator.card < k := Nat.lt_of_not_ge hsmall
  obtain ⟨x, hx⟩ := hS.1
  obtain ⟨y, hy⟩ := hS.2
  obtain ⟨hxl, hxr⟩ := Finset.mem_sdiff.mp hx
  obtain ⟨hyr, hyl⟩ := Finset.mem_sdiff.mp hy
  have hxs : x ∉ S.separator := by simp [separator, hxr]
  have hys : y ∉ S.separator := by simp [separator, hyl]
  obtain ⟨p⟩ := (hG.2 S.separator horder).preconnected ⟨x, hxs⟩ ⟨y, hys⟩
  exact hyl ((S.walk_same_side p).mp hxl)

end Separation
end HadwigerConstant.Graph
