import HadwigerConstant.Recursion.LargeStep
import HadwigerConstant.Recursion.SmallBase

/-!
# Full recursive weaving, manuscript Theorem list:weaving11.1

This is the manuscript's strong induction on the number of designated
labels. All internal graphs, paths, exceptional sets and models are
constructed. Cited external results remain exact named propositions
at this generic interface. No such proposition is introduced as an axiom.
-/
set_option autoImplicit false
namespace HadwigerConstant.Recursion
open Graph RootedHosts Arithmetic.EntryMargins Arithmetic.RootedTargetParameters
open scoped Classical
universe u

theorem recursive_weaving
    (hNP : Deletion.NorinPostleStatement.{u}) (hSmall : Deletion.SmallGraphChoosableStatement.{u})
    (hWood : WoodExtremalStatement.{u}) (hRoot : RootCliqueStatement.{u})
    (hCritical : CriticalConnectivityStatement.{u}) (hTW : ThomasWollanStatement.{u})
    (hTarget : ∀ t : ℕ, Real.exp 740 ≤ (t : ℝ) →
      MassedRootedTargetStatement.{u} (cliqueMatchingTarget (smallCliqueSize t) t)
        (smallCliqueSize t+2*t) ((52/5 : ℝ)*t))
    (listCase : Bool) (a : ℕ) : WeavingAt.{u} listCase a := by
  induction a using Nat.strong_induction_on with
  | h a ih =>
    by_cases ha0 : a ≤ paperReserveThreshold
    · intro m h hD V _ _ G hG hno hχ
      have hh : 2 ≤ h := by
        by_contra hlt
        have hOne : h=1 := by have h₁:=hD.1; have h₂:=hD.2.1; omega
        have hOrder : 0<Fintype.card V := by have hc:=hG.1; omega
        obtain ⟨v⟩ := Fintype.card_pos_iff.mp hOrder
        apply hno
        rw [hOne]
        exact hasCliqueMinor_one G v
      exact (no_small_label_instance hWood G listCase hD hh ha0 hno hχ).elim
    · exact large_weaving_step hNP hSmall hWood hRoot hCritical hTW hTarget ih (by omega)

assert_no_sorry recursive_weaving
#print axioms recursive_weaving
end HadwigerConstant.Recursion
