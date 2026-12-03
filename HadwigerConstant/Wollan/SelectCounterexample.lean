import HadwigerConstant.Wollan.Minimality

/-!
# Selecting the actual minimal pair from failure of the massed target theorem

This is the opening choice in8.8. It quantifies over actual finite vertex
types and uses the already proved order/incident-edge well ordering.
The desired rooted-target statement is not assumed to hold.
-/

set_option autoImplicit false
namespace HadwigerConstant.Wollan
open Graph Knitting
open scoped Classical
universe u v
variable {W : Type v} [Fintype W] (F : SimpleGraph W) (mass : ℝ)

theorem exists_minimal_of_failure
    (hBad : ¬ MassedRootedTargetStatement.{u} F (Fintype.card W) mass) :
    ∃ C : FiniteRootedGraph.{u}, IsMinimal F mass C := by
  apply exists_minimal F mass
  by_contra hNone
  have hNo : ∀ C : FiniteRootedGraph.{u}, ¬ Counterexample F mass C := not_exists.mp hNone
  apply hBad
  intro V _ _ G X hsize hmass pi
  by_contra htarget
  let C : FiniteRootedGraph.{u} :=
    { Vertex := V
      vertexFintype := inferInstance
      vertexDecidableEq := inferInstance
      graph := G
      roots := X }
  exact hNo C ⟨hsize, hmass, fun hGood => htarget (hGood pi)⟩

end HadwigerConstant.Wollan
