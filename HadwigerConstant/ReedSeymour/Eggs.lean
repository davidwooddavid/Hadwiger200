import HadwigerConstant.ReedSeymour.Touching
import HadwigerConstant.Graph.FractionalStrongDuality

/-!
# Actual eggs and their stable yolks

These are Reed--Seymour's weighted connected pieces from source(1.5)
and Section2. All weights are real. Only finite sums and ordered-field
inequalities are used, extending the source's rational formulation.
-/

set_option autoImplicit false
namespace HadwigerConstant.ReedSeymour
open Graph
open scoped Classical BigOperators
universe u
variable {V : Type u} [Fintype V] [DecidableEq V] {G : SimpleGraph V}

/-- The source egg contains a stable yolk of at least half its weight. -/
structure IsEgg (G : SimpleGraph V) (w : V → ℝ) (X : Finset V) : Prop where
  connected : (G.induce (X : Set V)).Connected
  yolk_exists : ∃ Y : Finset V, Y ⊆ X ∧ G.IsIndepSet (Y : Set V) ∧
    vertexWeight w X ≤ 2 * vertexWeight w Y

namespace IsEgg

/-- A literal chosen yolk for each egg. -/
noncomputable def yolk {w : V → ℝ} {X : Finset V} (h : IsEgg G w X) : Finset V :=
  h.yolk_exists.choose

theorem yolk_subset {w : V → ℝ} {X : Finset V} (h : IsEgg G w X) : h.yolk ⊆ X :=
  h.yolk_exists.choose_spec.1

theorem yolk_independent {w : V → ℝ} {X : Finset V} (h : IsEgg G w X) :
    G.IsIndepSet (h.yolk : Set V) := h.yolk_exists.choose_spec.2.1

theorem yolk_weight {w : V → ℝ} {X : Finset V} (h : IsEgg G w X) :
    vertexWeight w X ≤ 2 * vertexWeight w h.yolk := h.yolk_exists.choose_spec.2.2

end IsEgg

end HadwigerConstant.ReedSeymour
