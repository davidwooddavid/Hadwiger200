import HadwigerConstant.Colouring.UniformVerified

/-!
# The two exact main statements of HadwigerConstant

The finite seven-piece/thirteen-piece proofs and the three-range
uniformisation supply the manuscript's constants 200 and 219. Every cited
input is discharged by an actual checked theorem in the dependency tree.
The original finite-graph and null-graph conventions are retained.
-/

set_option autoImplicit false
namespace HadwigerConstant
universe u

theorem main_theorems : OrdinaryMainStatement.{u} ∧ ListMainStatement.{u} :=
  Colouring.main_theorems_of_paper_inputs Colouring.extremalDensity_verified
    Colouring.intermediateDensity_verified Colouring.ordinaryFinite_verified Colouring.listFinite_verified

/-- Every finite graph has chromatic number at most 200 times its Hadwiger number. -/
theorem ordinary_main : OrdinaryMainStatement.{u} := main_theorems.1

/-- Every finite graph has list chromatic number at most 219 times its Hadwiger number. -/
theorem list_main : ListMainStatement.{u} := main_theorems.2

end HadwigerConstant
