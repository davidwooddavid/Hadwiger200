import HadwigerConstant.Graph.RealParameters
import HadwigerConstant.Graph.VertexConnectivity

/-!
# The exact external Nguyen extraction statement

This named proposition is paper `pre:nguyen`. It is an explicit input until
Nguyen's proof is formalised. Defining the proposition asserts no theorem and
adds no axiom. The extracted object is an actual arbitrary subgraph, rather
than an induced graph or an already supplied connected host.
-/

namespace HadwigerConstant.Graph

universe u

open scoped Classical

noncomputable section

/-- The exact finite-graph extraction result cited as Nguyen, Theorem1.1,
in paper `pre:nguyen`. The arXiv2206.00561v2 version labels it Theorem1.2. -/
def NguyenExtraction : Prop :=
  ∀ (V : Type u) [Fintype V] [DecidableEq V] (G : SimpleGraph V) (k : ℕ),
    1 ≤ k → (49 / 16 : ℝ) * k ≤ chromaticNumberNat G →
      ∃ J : G.Subgraph, VertexConnected J.coe (k + 1) ∧
        (chromaticNumberNat G : ℝ) - 2 * k + 2 ≤ chromaticNumberNat J.coe

end

end HadwigerConstant.Graph
