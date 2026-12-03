import HadwigerConstant.Graph.Degeneracy
import Mathlib.Util.AssertNoSorry

/-!
# Exact degrees and orders of finite connected components

An induced connected component retains every neighbour of each of its
vertices. Two different components have disjoint supports, so their
orders sum to at most the original order. These helpers retain actual
component vertex types for the knitting and LRY arguments.
-/

set_option autoImplicit false

namespace HadwigerConstant.Graph

open scoped Classical

universe u
variable {V : Type u} [Fintype V] (G : SimpleGraph V)

noncomputable def componentNeighborEquiv (C : G.ConnectedComponent) (x : C.supp) :
    G.neighborSet x.val ≃ (G.induce C.supp).neighborSet x where
  toFun y := ⟨⟨y.val, C.mem_supp_of_adj_mem_supp x.property y.property⟩, y.property⟩
  invFun y := ⟨y.val.val, y.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem component_degree (C : G.ConnectedComponent) (x : C.supp) :
    (G.induce C.supp).degree x = G.degree x.val := by
  rw [degree_eq_nat_card_neighborSet, degree_eq_nat_card_neighborSet]
  exact (Nat.card_congr (componentNeighborEquiv G C x)).symm

theorem component_minDegree (C : G.ConnectedComponent) (d : ℕ) (hd : ∀ v, d ≤ G.degree v) :
    d ≤ (G.induce C.supp).minDegree := by
  letI : Nonempty C.supp := C.nonempty_supp.to_subtype
  apply SimpleGraph.le_minDegree_of_forall_le_degree
  intro x
  rw [component_degree]
  exact hd x.val

theorem component_order_lower (C : G.ConnectedComponent) (d : ℕ) (hd : ∀ v, d ≤ G.degree v) :
    d + 1 ≤ Fintype.card C.supp := by
  letI : Nonempty C.supp := C.nonempty_supp.to_subtype
  have hmin := component_minDegree G C d hd
  have hcard := (G.induce C.supp).minDegree_lt_card
  omega

theorem two_component_orders (C D : G.ConnectedComponent) (hCD : C ≠ D) :
    Fintype.card C.supp + Fintype.card D.supp ≤ Fintype.card V := by
  let f : C.supp ⊕ D.supp → V := Sum.elim Subtype.val Subtype.val
  have hd := SimpleGraph.pairwise_disjoint_supp_connectedComponent G hCD
  have hinj : Function.Injective f := by
    intro x y hxy
    cases x with
    | inl x =>
        cases y with
        | inl y => exact congrArg Sum.inl (Subtype.ext hxy)
        | inr y =>
            change x.val = y.val at hxy
            exact (Set.disjoint_left.mp hd x.property (hxy ▸ y.property)).elim
    | inr x =>
        cases y with
        | inl y =>
            change x.val = y.val at hxy
            exact (Set.disjoint_left.mp hd y.property (hxy ▸ x.property)).elim
        | inr y => exact congrArg Sum.inr (Subtype.ext hxy)
  simpa only [Fintype.card_sum] using Fintype.card_le_of_injective f hinj

assert_no_sorry component_degree
assert_no_sorry two_component_orders
#print axioms component_degree

end HadwigerConstant.Graph
