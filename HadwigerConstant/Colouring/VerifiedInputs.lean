import HadwigerConstant.Colouring.FinalAssembly
import HadwigerConstant.FiniteColouring.Result
import HadwigerConstant.WoodExtremal.Result

/-!
# The verified finite-colouring and extremal inputs of the final assembly

The complete thirteen-piece construction proves both finite bounds.
Wood's exact extremal theorem proves the small-order density input.
Only the intermediate-density input remains for the final uniformisation.
-/

set_option autoImplicit false
namespace HadwigerConstant.Colouring
open Graph
open scoped Classical
universe u

theorem extremalDensity_verified : ExtremalDensityInput.{u} := by
  intro V _ G t ht hV hno
  exact woodExtremal_verified.density_lt G t ht hV hno

theorem ordinaryFinite_verified : OrdinaryFiniteInput.{u} := by
  intro V _ G
  exact FiniteColouring.ordinary_finite G

theorem listFinite_verified : ListFiniteInput.{u} := by
  intro V _ G
  exact FiniteColouring.list_finite G

end HadwigerConstant.Colouring
