import HadwigerConstant.Graph.CliqueModel
import HadwigerConstant.Graph.ListColoring

/-!
# The two exact targets and their excluded-order formulations

The propositions below state Theorems `thm:ordinary-main` and `thm:main` of
`paper/main.tex`.  Defining these propositions does not prove them.  The only
results proved here are the null-graph cases and the elementary equivalence
with the excluded-order formulation used by the paper's final proof.

In particular, `200 * t` for a graph with no `K_t` minor would be weaker than
the target.  The faithful excluded-order coefficient is `200 * (t - 1)`,
and similarly `219 * (t - 1)` for list colouring.
-/

set_option autoImplicit false

namespace HadwigerConstant

open Graph
universe u

/-- The exact ordinary-colouring target, Theorem 1.1, proved in Main.lean. -/
def OrdinaryMainStatement : Prop :=
  ∀ (V : Type u) [Fintype V] (G : SimpleGraph V),
    G.chromaticNumber ≤ (200 * hadwigerNumber G : ℕ)

/-- The exact list-colouring target, Theorem 1.2.  The arbitrary-palette
interpretation is justified by `Choosable.listColorable`. Proved in Main.lean. -/
def ListMainStatement : Prop :=
  ∀ (V : Type u) [Fintype V] (G : SimpleGraph V),
    listChromaticNumber G ≤ 219 * hadwigerNumber G

/-- Excluded-order form of the ordinary target, including `t = 1`. -/
def OrdinaryExcludedOrderStatement : Prop :=
  ∀ (V : Type u) [Fintype V] (G : SimpleGraph V) (t : ℕ),
    1 ≤ t → ¬ HasCliqueMinor G t → G.Colorable (200 * (t - 1))

/-- Excluded-order form of the list target, including `t = 1`. -/
def ListExcludedOrderStatement : Prop :=
  ∀ (V : Type u) [Fintype V] (G : SimpleGraph V) (t : ℕ),
    1 ≤ t → ¬ HasCliqueMinor G t → Choosable G (219 * (t - 1))

/-- The ordinary null-graph case used at the end of the paper. -/
theorem ordinaryMain_null {V : Type u} [Fintype V] [IsEmpty V] (G : SimpleGraph V) :
    G.chromaticNumber ≤ (200 * hadwigerNumber G : ℕ) := by
  apply SimpleGraph.chromaticNumber_le_iff_colorable.mpr
  exact ⟨SimpleGraph.Coloring.ofIsEmpty⟩

/-- The list null-graph case used at the end of the paper. -/
theorem listMain_null {V : Type u} [Fintype V] [IsEmpty V] (G : SimpleGraph V) :
    listChromaticNumber G ≤ 219 * hadwigerNumber G := by
  apply listChromaticNumber_le_iff_choosable.mpr
  exact (choosable_zero_iff.mpr (inferInstance : IsEmpty V)).mono (Nat.zero_le _)

/-- The paper's substitution `t = had(G)+1` loses no factor or additive term. -/
theorem ordinaryMain_iff_excludedOrder :
    OrdinaryMainStatement.{u} ↔ OrdinaryExcludedOrderStatement.{u} := by
  constructor
  · intro h V _ G t _ hno
    apply SimpleGraph.chromaticNumber_le_iff_colorable.mp
    have hh : hadwigerNumber G ≤ t - 1 :=
      Nat.le_sub_one_of_lt ((noCliqueMinor_iff_hadwigerNumber_lt G).mp hno)
    exact (h V G).trans (by exact_mod_cast Nat.mul_le_mul_left 200 hh)
  · intro h V _ G
    apply SimpleGraph.chromaticNumber_le_iff_colorable.mpr
    simpa using h V G (hadwigerNumber G + 1) (by omega)
      (noCliqueMinor_succ_hadwigerNumber G)

/-- The same exact excluded-order conversion for Theorem 1.2. -/
theorem listMain_iff_excludedOrder :
    ListMainStatement.{u} ↔ ListExcludedOrderStatement.{u} := by
  constructor
  · intro h V _ G t _ hno
    apply listChromaticNumber_le_iff_choosable.mp
    have hh : hadwigerNumber G ≤ t - 1 :=
      Nat.le_sub_one_of_lt ((noCliqueMinor_iff_hadwigerNumber_lt G).mp hno)
    exact (h V G).trans (Nat.mul_le_mul_left 219 hh)
  · intro h V _ G
    apply listChromaticNumber_le_iff_choosable.mpr
    simpa using h V G (hadwigerNumber G + 1) (by omega)
      (noCliqueMinor_succ_hadwigerNumber G)

end HadwigerConstant
