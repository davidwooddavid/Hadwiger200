import HadwigerConstant.NorinSteiner.Vendor.WoodTweaking.KKYProofs
import HadwigerConstant.NorinSteiner.Vendor.WoodTweaking.TW16Main

/-!
# Kawarabayashi–Kostochka–Yu discharges the black box of Thomas–Wollan Theorem 1.6

`HadwigerConstant.KKY.egawaKKY` proves `HadwigerConstant.TW16.EgawaKKY` (TW Theorem 4.1,
the upper bound of Kawarabayashi–Kostochka–Yu, CPC 2006).  Plugging it into
`theorem16Strong_of_egawaKKY` gives Thomas–Wollan Theorem 1.6 unconditionally.
-/

namespace HadwigerConstant

open HadwigerConstant.TW16

universe u

/-- **TW Theorem 4.1** (Kawarabayashi–Kostochka–Yu, upper bound), unconditionally. -/
theorem egawaKKY_holds : EgawaKKY.{u} := KKY.egawaKKY.{u}

/-- **TW Theorem 1.6** (strong form), unconditionally. -/
theorem theorem16Strong_holds : Theorem16Strong.{u} :=
  theorem16Strong_of_egawaKKY egawaKKY_holds

/-- **TW Theorem 1.6** in Norin–Steiner's form, unconditionally. -/
theorem theorem16_holds : Theorem16.{u} :=
  theorem16_of_strong theorem16Strong_holds

#print axioms egawaKKY_holds
#print axioms theorem16Strong_holds
#print axioms theorem16_holds

end HadwigerConstant
