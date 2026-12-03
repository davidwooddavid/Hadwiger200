import HadwigerConstant.WoodExtremal.Vendor.Theorem
import HadwigerConstant.WoodExtremal.ModelBridge

/-!
# The verified explicit extremal theorem and its list-colouring consequence

The graph-theoretic theorem and finite kernel certificates are Wood's supplied
Lean formalisation, with only module import paths adapted. ModelBridge proves
the exact correspondence with this project's minor definition. The list bound
then follows by applying the density statement to every actual induced subgraph
and using the checked reverse-degeneracy list-colouring proof.
-/

namespace HadwigerConstant.Graph
open scoped Classical
universe u

/-- The exact source input pre:kostochka, with all graph and arithmetic
dependencies checked by Lean's kernel. -/
theorem woodExtremal_verified : WoodExtremalStatement.{u} := by
  intro V _ _ G s hs hV he
  have hcard : 1 ≤ Fintype.card V := Fintype.card_pos_iff.mpr hV
  apply woodHasKMinor_iff_hasCliqueMinor.mp
  apply KtMinor45.kt_minor_45 s hs V G hcard
  simpa only [edgeCount, show (4.5 : ℝ) = 9/2 by norm_num] using he

/-- The list-colouring conclusion of pre:kostochka, with the exact coefficient
9s sqrt(log s)+1 and the paper's real upper-bound convention. -/
theorem listChromaticNumber_le_wood_extremal {V : Type u} [Fintype V]
    (G : SimpleGraph V) (s : ℕ) (hs : 2 ≤ s) (hno : ¬ HasCliqueMinor G s) :
    (listChromaticNumber G : ℝ) ≤ 9*(s : ℝ)*Real.sqrt (Real.log s)+1 := by
  have hr : 0 ≤ (9 : ℝ)/2*s*Real.sqrt (Real.log s) := by positivity
  have hsub : ∀ S : Set V, S.Nonempty →
      density (G.induce S) < (9 : ℝ)/2*s*Real.sqrt (Real.log s) := by
    intro S hS
    exact woodExtremal_verified.density_lt (G.induce S) s hs hS.to_subtype
      (noCliqueMinor_induce G S hno)
  calc
    _ ≤ 2*((9 : ℝ)/2*s*Real.sqrt (Real.log s))+1 :=
      listChromaticNumber_le_of_induced_density_bound G hr hsub
    _ = _ := by ring

end HadwigerConstant.Graph
