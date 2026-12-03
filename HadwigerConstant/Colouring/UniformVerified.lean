import HadwigerConstant.Colouring.VerifiedInputs
import HadwigerConstant.IntermediateDensity.Result

/-!
# Removing the additive reserve with the proved density theorems

This is the three-range proof of Lemma12.3. The extremal and90t density
inputs are discharged. The only finite-bound hypothesis is the one in
the lemma's own statement, with its complete additive reserve.
-/

set_option autoImplicit false
namespace HadwigerConstant.Colouring
open Graph Arithmetic.EntryMargins Arithmetic.Uniformisation
open scoped Classical
universe u

theorem uniform_bound_verified {V : Type u} [Fintype V] (G : SimpleGraph V)
    (listCase : Bool) (M : ℝ) (hM : 0 ≤ M ∧ M ≤ 300)
    (hfinite : (colourNumber G listCase : ℝ) ≤
      M * ((hadwigerNumber G : ℝ) + 1) + 10000 * (paperReserveThreshold : ℝ) + 2000) :
    (colourNumber G listCase : ℝ) ≤ uniformCoefficient M * hadwigerNumber G := by
  apply uniform_of_density_and_finite_inputs G listCase M hM hfinite
  · intro t ht S hS hno
    exact extremalDensity_verified S (G.induce S) t ht hS.to_subtype hno
  · intro t _ht hlo hhi S hS hno
    exact intermediateDensity_verified S (G.induce S) t hlo (by linarith) hS.to_subtype hno

end HadwigerConstant.Colouring
