import HadwigerConstant.NorinSteiner.Vendor.WoodTweaking.TWDProofs
import HadwigerConstant.NorinSteiner.Vendor.WoodTweaking.KKYMain

/-!
# Thomas–Wollan Corollary 1.2 (`TWDensity`), unconditionally

A `2m`-connected graph `H` with `|E(H)| ≥ 5m|V(H)|` is `m`-linked.  Obtained from
`twDensity_of_steps` (`TWDDefs.lean`), the two generic steps proved in
`TWDProofs.lean`, and TW Theorem 1.6 (`theorem16Strong_holds`, `KKYMain.lean`).
-/

namespace HadwigerConstant

open HadwigerLean

universe u

/-- **Thomas–Wollan Corollary 1.2** with constant `5`, unconditionally. -/
theorem twDensity_holds : TWDensity.{u} :=
  TWD.twDensity_of_steps TWD.noRigidHolds TWD.extremalHolds theorem16Strong_holds

/-- `Hub.hub` with the `TWDensity` hypothesis discharged. -/
theorem hub_unconditional {V : Type u} [Fintype V] [DecidableEq V]
    (F : SimpleGraph V) (m : ℕ) (hm : 1 ≤ m)
    (hχ : ⌈(25 * m : ℝ) / 2⌉₊ + 1 ≤ chromatic F) :
    ∃ (X : Type u) (_ : Fintype X) (_ : DecidableEq X) (g : X ↪ V),
      Linkedness.KLinked (F.comap g) m ∧ 10 * m < Fintype.card X ∧
      chromatic (F.comap g) ≤ ⌈(25 * m : ℝ) / 2⌉₊ + 1 :=
  hub twDensity_holds F m hm hχ

#print axioms twDensity_holds
#print axioms hub_unconditional

end HadwigerConstant
