import HadwigerConstant.NorinSteiner.Vendor.WoodTweaking.TW16Local
import HadwigerConstant.NorinSteiner.Vendor.WoodTweaking.TW16Flip
import HadwigerConstant.NorinSteiner.Vendor.WoodTweaking.TW16Claim410
import HadwigerConstant.NorinSteiner.Vendor.WoodTweaking.TW16RTilde

/-!
# Thomas–Wollan, Theorem 1.6: final assembly

Discharges every claim hypothesis of `mainCore_of_claims` from the proved claim theorems
in `TW16Local`, `TW16Flip`, `TW16Claim410` and `TW16RTilde`, and derives
`Theorem16Strong` (and `Theorem16`) from the black box `EgawaKKY` (TW Theorem 4.1).
-/

namespace HadwigerConstant
namespace TW16

open HadwigerLean HadwigerLean.Linkedness PL

universe u

section Assembly

variable {V : Type u} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {k : ℕ} {P : IndexedPairs (Fin k) V}

/-- All flip-group claims (4.6–4.9, F1, RelSymm, RelInv, M1, M2) under `Setting`. -/
theorem flip_claims (S : Setting G P) :
    Claim4_6 G P ∧ Claim4_6c G P ∧ ClaimF1 G P ∧ ClaimRelSymm G P ∧ ClaimRelInv G P ∧
      Claim4_7 G P ∧ Claim4_8 G P ∧ Claim4_8R G P ∧ Claim4_9 G P ∧ ClaimM1 G P ∧
      ClaimM2 G P :=
  flip_claims_of_base S claimF0 claimFcomm (claim4_4 S) (claim4_4d S)

/-- Lemma O0 (Claim 4.10 ⇒ O0) under `Setting`. -/
theorem claimO0_of_setting (hE : EgawaKKY.{u}) (S : Setting G P) : ClaimO0 G P := by
  obtain ⟨_, h46c, _, _, hRelInv, h47, _, _, _, _, _⟩ := flip_claims S
  exact claimO0 S
    (claim4_10 S hE (claimA3 S) claimA4 (claimA6cor S) claim4_2a claim4_2b (claim4_3 S)
      (claim4_3a S) (claim4_4 S) (claim4_4d S) (claim4_5 S) h46c h47 claimF0 claimF0exists
      hRelInv)

/-- The choices `(L_a, v_a)` exist for every optimal linkage. -/
theorem claimChoice_of_setting (S : Setting G P) (O : Opt G P) : ClaimChoice O := by
  obtain ⟨_, h46c, _, _, hRelInv, h47, _, _, h49, _, hM2⟩ := flip_claims S
  have hD9 : ClaimD9 O := claimD9 S hRelInv (claim4_5 S) h47 O
  refine claimChoice S O (claimChoice12 S O hD9) (fun C => ?_)
  have hD12a := claimD12a S hM2 C
  have h413 := claim4_13 S hD9 C hD12a (claimA3 S) (claimA6cor S) claim4_2b (claim4_4 S)
    (claim4_4d S) h46c h49 (claimT0 S O) claimF0exists
  exact claim4_14 S hD9 C hD12a (claimT1 S O hD9 claim4_2b) h413

/-- The final count. -/
theorem claimFinal_of_setting (hE : EgawaKKY.{u}) (S : Setting G P) (O : Opt G P)
    (C : Choice O) : ClaimFinal C := by
  obtain ⟨_, h46c, _, _, hRelInv, h47, _, _, h49, hM1, hM2⟩ := flip_claims S
  have hD9 : ClaimD9 O := claimD9 S hRelInv (claim4_5 S) h47 O
  have h411 := claim4_11 S O hD9 h46c claimF0
  have h415 := claim4_15 S O hD9 (claim4_4 S) h46c h411 claimF0
  have h416 := claim4_16 S O hD9 hM1 h415 (claim4_4d S) h46c claimF0 claimF0exists
  have h412 := claim4_12 hE S O hD9 (claimA3 S) (claimA6cor S) claim4_2b (claim4_4d S) h46c
    h411 claimF0exists
  have hD12a := claimD12a S hM2 C.toChoice12
  have hD12b := claimD12b S hM2 C
  have h413 := claim4_13 S hD9 C.toChoice12 hD12a (claimA3 S) (claimA6cor S) claim4_2b
    (claim4_4 S) (claim4_4d S) h46c h49 (claimT0 S O) claimF0exists
  have h414 := claim4_14 S hD9 C.toChoice12 hD12a (claimT1 S O hD9 claim4_2b) h413
  have h417 := claim4_17 S C hD12a hD12b h416 h49
  have h418 := claim4_18 S C hD12a h416 hM2
  have h419 := claim4_19 S C hD12a hD12b h418
  have h420 := claim4_20 hE S C hD12b h413 h414
  exact claimFinal S C h49 h412 h414 h417 h419 h420 hD12a hD12b

end Assembly

/-- `MainCore` from `EgawaKKY`. -/
theorem mainCore_of_egawaKKY (hE : EgawaKKY.{u}) : MainCore.{u} := by
  refine mainCore_of_claims ?_ ?_ ?_
  · intro V _ _ G _ k P S
    exact claimO0_of_setting hE S
  · intro V _ _ G _ k P S O
    exact claimChoice_of_setting S O
  · intro V _ _ G _ k P S O C
    exact claimFinal_of_setting hE S O C

/-- **Thomas–Wollan, Theorem 1.6** (strong form, with `|T| ≥ 2k`), assuming TW Theorem 4.1
(`EgawaKKY`). -/
theorem theorem16Strong_of_egawaKKY (hE : EgawaKKY.{u}) : Theorem16Strong.{u} :=
  theorem16Strong_of_core (mainCore_of_egawaKKY hE)

/-- **Thomas–Wollan, Theorem 1.6** in Norin–Steiner's form, assuming `EgawaKKY`. -/
theorem theorem16_of_egawaKKY (hE : EgawaKKY.{u}) : Theorem16.{u} :=
  theorem16_of_strong (theorem16Strong_of_egawaKKY hE)

#print axioms theorem16Strong_of_egawaKKY

end TW16
end HadwigerConstant
