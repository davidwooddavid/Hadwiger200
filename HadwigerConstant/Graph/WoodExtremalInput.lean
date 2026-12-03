import HadwigerConstant.Graph.MinorTransport
import HadwigerConstant.Graph.Density

/-!
# The exact explicit extremal minor input

This named proposition is manuscript pre:kostochka, the explicit
4.5*s*sqrt(log s) density theorem credited there to Wood. It is proved as
`HadwigerConstant.Graph.woodExtremal_verified` in
HadwigerConstant/WoodExtremal/Result.lean, from Wood's vendored Lean
development. Defining the proposition adds no axiom. Its strict density
contrapositive below is proved from the exact non-null edge-threshold
statement.
-/

set_option autoImplicit false
namespace HadwigerConstant.Graph

open scoped Classical
universe u

/-- The exact non-null extremal minor theorem stated as pre:kostochka. -/
def WoodExtremalStatement : Prop :=
  ∀ (V : Type u) [Fintype V] [DecidableEq V] (G : SimpleGraph V) (s : ℕ),
    2 ≤ s → Nonempty V →
    ((9 : ℝ) / 2 * s * Real.sqrt (Real.log s)) * Fintype.card V ≤ (edgeCount G : ℝ) →
      HasCliqueMinor G s

/-- The strict density consequence used in district extraction and wovenness. -/
theorem WoodExtremalStatement.density_lt (hWood : WoodExtremalStatement.{u})
    {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V) (s : ℕ)
    (hs : 2 ≤ s) (hV : Nonempty V) (hno : ¬ HasCliqueMinor G s) :
    density G < (9 : ℝ) / 2 * s * Real.sqrt (Real.log s) := by
  by_contra h
  have hle := le_of_not_gt h
  have hcard : (0 : ℝ) < Fintype.card V := by
    exact_mod_cast (Fintype.card_pos_iff.mpr hV)
  exact hno (hWood V G s hs hV ((le_div_iff₀ hcard).mp hle))

end HadwigerConstant.Graph
