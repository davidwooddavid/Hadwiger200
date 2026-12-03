import HadwigerConstant.Recursion.RootedCore
import HadwigerConstant.Recursion.RootCliqueInput

/-! # Testing K_(2a) before the actual seven-piece recursive construction -/
set_option autoImplicit false
namespace HadwigerConstant.Recursion
open Graph Separation Arithmetic.Assembly Arithmetic.EntryMargins Arithmetic.RootedTargetParameters
open scoped Classical
universe u
variable {V : Type u} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
variable {listCase : Bool} {a h : ℕ}

/-- Every prescribed root assignment is handled, first by the exact
rooted-clique theorem when K_(2a) exists and otherwise by actual separation. -/
theorem rooted_complete_from_recursive_host
    (hIH : ∀ b<a, WeavingAt.{u} listCase b)
    (ha0 : paperReserveThreshold<a) (hah : a ≤ h)
    (hHost : VertexConnected G (4*a))
    (hχ : (recursiveCoefficient listCase-initialHostLoss listCase)*a+
      10000*(paperReserveThreshold : ℝ) ≤ (colourKind listCase).value G)
    (hNP : Deletion.NorinPostleStatement.{u}) (hSmall : Deletion.SmallGraphChoosableStatement.{u})
    (hWood : WoodExtremalStatement.{u}) (hRoot : RootCliqueStatement.{u})
    (hno : ¬ HasCliqueMinor G h)
    (hTarget : ∀ t : ℕ, Real.exp 740 ≤ (t : ℝ) →
      MassedRootedTargetStatement.{u} (cliqueMatchingTarget (smallCliqueSize t) t)
        (smallCliqueSize t+2*t) ((52/5 : ℝ)*t)) : RootedComplete G (Fin a) := by
  have ha0R : (paperReserveThreshold : ℝ)<a := by exact_mod_cast ha0
  have haR : (10 : ℝ)^10 ≤ a := paper_reserve_threshold_large.le.trans ha0R.le
  have ha1 : 1 ≤ a := by omega
  have haPos : (0 : ℝ)<a := by exact_mod_cast (show 0<a by omega)
  let t := min h (2*a)
  have hat : a ≤ t := le_min hah (by omega)
  have hta : t ≤ 2*a := min_le_right _ _
  have hExp : Real.exp 740 ≤ (t : ℝ) :=
    (Nat.le_ceil (Real.exp (740 : ℝ))).trans (ha0R.le.trans (by exact_mod_cast hat))
  intro roots hRoots
  by_cases hC : HasCliqueMinor G t
  · have ht : t=2*a := by
      by_cases hh : h ≤ 2*a
      · have ht : t=h := min_eq_left hh
        exact (hno (ht ▸ hC)).elim
      · exact min_eq_right (by omega)
    exact hRoot V G a ha1 (hHost.mono _ (by omega)) (ht ▸ hC) roots hRoots
  · let θ : ℝ := t/a
    have hScale : θ*a=t := by dsimp [θ]; exact div_mul_cancel₀ _ (ne_of_gt haPos)
    have hθ : θ ≤ 2 := by
      dsimp [θ]
      apply (div_le_iff₀ haPos).2
      exact_mod_cast hta
    exact rooted_model_from_recursive_host hIH haR hat hta hθ hScale hHost hχ hNP hSmall hWood hExp hC
      (hTarget t hExp) roots hRoots

end HadwigerConstant.Recursion
