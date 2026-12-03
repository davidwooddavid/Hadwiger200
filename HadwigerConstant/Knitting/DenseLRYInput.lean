import HadwigerConstant.Knitting.SingletonExtension
import HadwigerConstant.Graph.ComponentDegrees

/-!
# The explicitly named LRY input in the dense-forest argument

This proposition is the exact doubled degree form of the external LRY
theorem at a fixed terminal count. It is an input, never an axiom. The
lemmas below prove the component-order consequences that Section4 uses
until the independent proof of this input is available.
-/

set_option autoImplicit false

namespace HadwigerConstant.Knitting.DenseForest

open scoped Classical

universe u

def LRYDegreeInput (m : ℕ) : Prop :=
  ∀ (V : Type u) [Fintype V] [DecidableEq V] (G : SimpleGraph V),
    2 * m + 3 ≤ Fintype.card V →
    (∀ v, Fintype.card V + m ≤ 2 * G.degree v + 2) → Knitted G m

variable {V : Type u} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {m d : ℕ}

theorem LRYDegreeInput.nonknitted_component_order (hLRY : LRYDegreeInput.{u} m)
    (hdlarge : 2 * m + 2 ≤ d) (hd : ∀ v, d ≤ G.degree v)
    (C : G.ConnectedComponent) (hC : ¬ Knitted (G.induce C.supp) m) :
    2 * d + 3 ≤ Fintype.card C.supp + m := by
  by_contra h
  have hn := Graph.component_order_lower G C d hd
  simp only [← Nat.card_eq_fintype_card] at hn h
  apply hC
  apply hLRY C.supp (G.induce C.supp) (by
    simp only [← Nat.card_eq_fintype_card]
    omega)
  intro v
  have heq := Graph.component_degree G C v
  simp only [Graph.degree_eq_nat_card_neighborSet] at heq ⊢
  rw [heq]
  simp only [← Nat.card_eq_fintype_card]
  rw [← Graph.degree_eq_nat_card_neighborSet]
  have hv := hd v.val
  omega

theorem LRYDegreeInput.connected_of_nonknitted_components [Nonempty V]
    (hLRY : LRYDegreeInput.{u} m) (hdlarge : 2 * m + 2 ≤ d)
    (hd : ∀ v, d ≤ G.degree v) (hgap : Fintype.card V + 2 * m < 4 * d + 6)
    (hnot : ∀ C : G.ConnectedComponent, ¬ Knitted (G.induce C.supp) m) : G.Connected := by
  by_contra hconn
  have hpre : ¬ G.Preconnected := fun h => hconn { preconnected := h, nonempty := inferInstance }
  change ¬ ∀ x y, G.Reachable x y at hpre
  push Not at hpre
  obtain ⟨x, y, hxy⟩ := hpre
  let C := G.connectedComponentMk x
  let D := G.connectedComponentMk y
  have hCD : C ≠ D := fun h => hxy (SimpleGraph.ConnectedComponent.eq.mp h)
  have hC := hLRY.nonknitted_component_order hdlarge hd C (hnot C)
  have hD := hLRY.nonknitted_component_order hdlarge hd D (hnot D)
  have hcard := Graph.two_component_orders G C D hCD
  simp only [← Nat.card_eq_fintype_card] at hC hD hcard hgap
  omega

assert_no_sorry LRYDegreeInput.nonknitted_component_order
assert_no_sorry LRYDegreeInput.connected_of_nonknitted_components
#print axioms LRYDegreeInput.connected_of_nonknitted_components

end HadwigerConstant.Knitting.DenseForest
