import HadwigerConstant.Graph.Linkedness
import Mathlib.Combinatorics.SimpleGraph.Finite

/-! # The exact degree-linkage theorem cited by Thomas--Wollan

This is a named statement, not an axiom. Its proof is still pending.
It is Theorem4.1 of Thomas--Wollan, European J.Combin.26(2005),309--324,
attributed there to Egawa et al.and independently Kawarabayashi et al.
The additive formulation preserves both thresholds over natural numbers.
-/

set_option autoImplicit false
namespace HadwigerConstant.Linkage.ThomasWollan
open Graph
open scoped Classical
universe u

def DegreeLinkedStatement : Prop :=
  ∀ (V : Type u) [Fintype V] [DecidableEq V] (G : SimpleGraph V) (k : ℕ),
    2 ≤ k → 3 * k ≤ Fintype.card V →
    (4 * k ≤ Fintype.card V → Fintype.card V + 2 * k ≤ 2 * G.minDegree + 3) →
    (Fintype.card V < 4 * k → Fintype.card V + 5 * k ≤ 3 * G.minDegree + 5) →
    Linked G k

end HadwigerConstant.Linkage.ThomasWollan
