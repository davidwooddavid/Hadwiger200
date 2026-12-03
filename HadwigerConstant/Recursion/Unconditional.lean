import HadwigerConstant.Recursion.Verified
import HadwigerConstant.Wollan.SmallMassedVerified

/-! # Unconditional recursive weaving, manuscript Theorem11.1 -/
set_option autoImplicit false
namespace HadwigerConstant.Recursion
universe u

/-- All source inputs, including the manuscript's own8.8 construction,
are discharged. The conclusion uses the exact C,I,x and additive reserve. -/
theorem recursive_weaving_unconditional (listCase : Bool) (a : ℕ) : WeavingAt.{u} listCase a :=
  recursive_weaving_of_massed_target Wollan.small_massed_target_verified listCase a

assert_no_sorry recursive_weaving_unconditional
#print axioms recursive_weaving_unconditional
end HadwigerConstant.Recursion
