import HadwigerConstant.Wollan.LowDegree
import HadwigerConstant.Wollan.UniversalObstruction

/-!
# The complete Wollan structural theorem pre:wollan

This is paper Theorem3.12, with all three conclusions and the explicit
three-root hypothesis in part(b). The two-stage minimum, real mass,
common-neighbour correction and actual universal-subgraph exclusion
use precisely the paper's rooted-target conventions.
-/

set_option autoImplicit false
namespace HadwigerConstant.Wollan
open Graph Knitting
open scoped Classical
universe u v
variable {W : Type v} [Fintype W] {F : SimpleGraph W} {mass : ℝ}

/-- Paper Theorem3.12. The root correction counts exactly the neighbours
of v in X other than u. Nat.floor is the ordinary floor here because
the stated mass is nonnegative. -/
theorem minimal_structure (C : FiniteRootedGraph.{u}) (h : IsMinimal F mass C)
    (hMass : (Fintype.card W : ℝ) ≤ mass) :
    (∀ u v, C.graph.Adj u v → u ∉ C.roots → v ∉ C.roots →
      Nat.floor mass ≤ (commonNeighbours C.graph u v).card) ∧
    (∀ u v, C.graph.Adj u v → u ∈ C.roots → v ∉ C.roots →
      Nat.floor mass - (otherRootNeighbours (G := C.graph) C.roots u v).card ≤
        (commonNeighbours C.graph u v).card) ∧
    (3 ≤ C.roots.card → ∃ v, v ∉ C.roots ∧ (C.graph.degree v : ℝ) ≤ 2*mass) ∧
    ∀ H : C.graph.Subgraph, ¬ TargetUniversal H.coe F := by
  have h0 : 0 ≤ mass := (Nat.cast_nonneg (Fintype.card W)).trans hMass
  have hSize : (C.roots.card : ℝ) ≤ mass :=
    (show (C.roots.card : ℝ) ≤ Fintype.card W by exact_mod_cast h.1.1).trans hMass
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro u v huv hu hv
    exact (common_neighbours_minimal_counterexample C h h0 huv hv).2.1 hu
  · intro u v huv hu hv
    exact (common_neighbours_minimal_counterexample C h h0 huv hv).2.2 hu
  · exact exists_low_degree_nonroot C h hSize
  · exact minimal_counterexample_no_universal_subgraph C h

end HadwigerConstant.Wollan
