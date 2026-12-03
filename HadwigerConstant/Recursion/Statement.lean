import HadwigerConstant.Recursion.Parameters
import HadwigerConstant.Graph.Groups
import HadwigerConstant.Graph.VertexConnectivity

/-! # The exact parameter domain and induction statement of recursive weaving -/

set_option autoImplicit false
namespace HadwigerConstant.Recursion
open Graph
universe u

def Domain (a m h : ℕ) : Prop :=
  1 ≤ a ∧ a ≤ h ∧ h ≤ 6*a ∧ a ≤ m ∧ m ≤ 4*h ∧ 2*m ≤ 27*a

/-- The doubled last domain inequality is the paper's exact13.5*a
upper bound. No rooted model or host conclusion is assumed here. -/
def WeavingAt (listCase : Bool) (a : ℕ) : Prop :=
  ∀ (m h : ℕ), Domain a m h →
    ∀ (V : Type u) [Fintype V] [DecidableEq V] (G : SimpleGraph V),
      VertexConnected G (m+a) → ¬ HasCliqueMinor G h →
      psi listCase a h ≤ ((colourKind listCase).value G : ℝ) → GroupWoven G a m

end HadwigerConstant.Recursion
