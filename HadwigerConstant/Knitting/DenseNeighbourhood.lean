import HadwigerConstant.Knitting.MassAssembly

/-!
# The dense-neighbourhood implication in the knitting proof

This proposition isolates Section4's remaining partial-forest argument.
It is an explicit proof obligation, not an axiom or a proved theorem.
The minimal-counterexample argument uses this implication on the actual
closed neighbourhood whose order and degrees have been verified.
-/

set_option autoImplicit false
namespace HadwigerConstant.Knitting

open scoped Classical

universe u

/-- The exact dense-graph implication proved by the partial-forest portion
of Section4. Its witness is an actual induced universal piece. -/
def DenseUniversalStatement (m a s : ℕ) : Prop :=
  ∀ (V : Type u) [Fintype V] [DecidableEq V] (H : SimpleGraph V),
    Fintype.card V ≤ 2 * massCoefficient m a s + 1 →
    massCoefficient m a s - s + 1 ≤ H.minDegree →
    ∃ K : Set V, Universal (H.induce K) m a s

end HadwigerConstant.Knitting
