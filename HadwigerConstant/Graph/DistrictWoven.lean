import HadwigerConstant.Graph.MassedWoven
import HadwigerConstant.Graph.WovenMonotonicity
import HadwigerConstant.Arithmetic.RootedTargetGamma

/-!
# The final district wovenness implication

This is the proof of8.9 with only8.8's precise massed-target conclusion
still exposed. Every actual parameter, connectivity, order and monotonicity
step is discharged. No massed-target theorem is asserted as an axiom.
-/

set_option autoImplicit false
namespace HadwigerConstant.Graph
open Arithmetic.RootedTargetParameters
open scoped Classical
universe u

/-- The exact8.9 construction from the pending8.8 massed-target instance. -/
theorem district_woven_of_massed_target
    (t : ℕ) (hlarge : Real.exp 740 ≤ (t : ℝ))
    (hTarget : MassedRootedTargetStatement.{u} (cliqueMatchingTarget (smallCliqueSize t) t)
      (smallCliqueSize t + 2 * t) ((52 / 5 : ℝ) * t))
    {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (hG : VertexConnected G ⌈(201 / 100 : ℝ) * t⌉₊)
    (hedges : (52 / 5 : ℝ) * t * Fintype.card V ≤ (edgeCount G : ℝ))
    (s q : ℕ) (_hs : 1 ≤ s) (hss : s ≤ smallCliqueSize t) (hqt : q ≤ t) :
    Woven G s q := by
  have htpos : 0 < (t : ℝ) := (Real.exp_pos _).trans_le hlarge
  obtain ⟨hs0, hsUpper⟩ := small_clique_bounds t hlarge
  have hmass : ((smallCliqueSize t + 2 * t : ℕ) : ℝ) ≤ (52 / 5 : ℝ) * t := by
    push_cast
    nlinarith only [hsUpper, htpos]
  have hceil : (201 / 100 : ℝ) * t ≤ (⌈(201 / 100 : ℝ) * t⌉₊ : ℝ) := Nat.le_ceil _
  have hkR : ((2 * smallCliqueSize t + 2 * t : ℕ) : ℝ) ≤ (⌈(201 / 100 : ℝ) * t⌉₊ : ℝ) := by
    push_cast
    nlinarith only [hsUpper, htpos, hceil]
  have hk : 2 * smallCliqueSize t + 2 * t ≤ ⌈(201 / 100 : ℝ) * t⌉₊ := by exact_mod_cast hkR
  have hG0 := hG.mono G hk
  have hW := woven_of_massed_target (show 1 ≤ smallCliqueSize t by omega)
    ((52 / 5 : ℝ) * t) hmass hTarget G hedges hG0
  exact hW.mono hss hqt (by have h := hG0.1; omega)

end HadwigerConstant.Graph
