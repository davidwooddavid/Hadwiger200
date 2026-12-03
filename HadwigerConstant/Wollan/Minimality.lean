import HadwigerConstant.Wollan.Targets
import HadwigerConstant.Knitting.Minimality

/-!
# Exact arbitrary-target, real-mass minimal pairs

This is the two-stage choice in pre:wollan and the original Wollan
Section2. Graph order is minimised first, and incident non-root edges
second. This generic interface is independent of the larger knitting
mass coefficient and is shared by8.8 and the Thomas--Wollan input.
-/

set_option autoImplicit false
namespace HadwigerConstant.Wollan
open Graph Knitting
open scoped Classical
universe u v
variable {W : Type v} [Fintype W] (F : SimpleGraph W) (mass : ℝ)

def Counterexample (C : FiniteRootedGraph.{u}) : Prop :=
  C.roots.card ≤ Fintype.card W ∧ Massed C.graph C.roots mass ∧
    ¬ TargetGood C.graph C.roots F

def IsMinimal (C : FiniteRootedGraph.{u}) : Prop :=
  Counterexample F mass C ∧
  (∀ D : FiniteRootedGraph.{u}, Counterexample F mass D → C.order ≤ D.order) ∧
  (∀ D : FiniteRootedGraph.{u}, Counterexample F mass D → D.order = C.order →
    C.nonrootEdges ≤ D.nonrootEdges)

/-- No counterexample is asserted to exist. If one exists, the exact
source two-stage minimal pair can be chosen. -/
theorem exists_minimal (hex : ∃ C : FiniteRootedGraph.{u}, Counterexample F mass C) :
    ∃ C : FiniteRootedGraph.{u}, IsMinimal F mass C := by
  obtain ⟨C, hC, horder, hedges, _⟩ := FiniteRootedGraph.exists_minimal (Counterexample F mass) hex
  exact ⟨C, hC, horder, hedges⟩

theorem IsMinimal.good_of_smaller {C : FiniteRootedGraph.{u}} (h : IsMinimal F mass C)
    (D : FiniteRootedGraph.{u}) (hsize : D.roots.card ≤ Fintype.card W)
    (hsmall : D.order < C.order) (hmass : Massed D.graph D.roots mass) :
    TargetGood D.graph D.roots F := by
  by_contra hbad
  exact (not_lt_of_ge (h.2.1 D ⟨hsize, hmass, hbad⟩)) hsmall

theorem IsMinimal.good_of_fewer_edges {C : FiniteRootedGraph.{u}} (h : IsMinimal F mass C)
    (D : FiniteRootedGraph.{u}) (hsize : D.roots.card ≤ Fintype.card W)
    (hsame : D.order = C.order) (hfewer : D.nonrootEdges < C.nonrootEdges)
    (hmass : Massed D.graph D.roots mass) : TargetGood D.graph D.roots F := by
  by_contra hbad
  exact (not_lt_of_ge (h.2.2 D ⟨hsize, hmass, hbad⟩ hsame)) hfewer

theorem Counterexample.roots_two_le {C : FiniteRootedGraph.{u}}
    (h : Counterexample F mass C) : 2 ≤ C.roots.card := by
  by_contra hn
  exact h.2.2 (targetGood_of_card_le_one (by omega))

theorem Counterexample.nonroots_nonempty {C : FiniteRootedGraph.{u}}
    (h : Counterexample F mass C) : C.rootsᶜ.Nonempty := h.2.1.nonroots_nonempty C.graph

end HadwigerConstant.Wollan
