import HadwigerConstant.History.Result
import HadwigerConstant.Deletion.Verified

/-!
# The unconditional complete history-deletion lemma

This is paper hist:lemma. Both final states are included, with the actual
minimum initial path system or the trivial footprint equal to the tips.
The exact source sequence, rounding, density and neighbour arguments were
proved in the original result. Both formerly explicit upstream inputs are
now discharged by checked theorems.
-/

set_option autoImplicit false
namespace HadwigerConstant.History
open Graph Paths Deletion Arithmetic.HistoryEstimates
open scoped Classical
universe u
variable {V : Type u} [Fintype V] {G : SimpleGraph V} {t a n : ℕ}

theorem history_deletion_verified (H : Sequence G t a n) (I : InitialBatch G (H.state 0))
    (ha : 1 ≤ a) (E : Ending H) (ht : Real.exp 740 ≤ (t : ℝ)) (hno : ¬ HasCliqueMinor G t)
    (hat : a ≤ t) (hn : (E.rounds : ℝ) ≤ historyRounds (Real.log t)) :
    (listChromaticNumber G : ℝ) - (18628 / 1000 : ℝ) * t ≤
      listChromaticNumber (G.induce ((E.footprintᶜ : Finset V) : Set V)) ∧
    (chromaticNumberNat (G.induce (E.footprint : Set V)) : ℝ) ≤ (18628 / 1000 : ℝ) * t ∧
    (chromaticNumberNat G : ℝ) - (18628 / 1000 : ℝ) * t ≤
      chromaticNumberNat (G.induce ((E.footprintᶜ : Finset V) : Set V)) :=
  history_deletion H I ha E norinPostle_verified smallGraphChoosable_verified ht hno hat hn

theorem history_deletion_of_tips_verified (H : Sequence G t a n) (hF : (H.state 0).footprint = (H.state 0).tips)
    (ha : 1 ≤ a) (E : Ending H) (ht : Real.exp 740 ≤ (t : ℝ)) (hno : ¬ HasCliqueMinor G t)
    (hat : a ≤ t) (hn : (E.rounds : ℝ) ≤ historyRounds (Real.log t)) :
    (listChromaticNumber G : ℝ) - (18628 / 1000 : ℝ) * t ≤
      listChromaticNumber (G.induce ((E.footprintᶜ : Finset V) : Set V)) ∧
    (chromaticNumberNat (G.induce (E.footprint : Set V)) : ℝ) ≤ (18628 / 1000 : ℝ) * t ∧
    (chromaticNumberNat G : ℝ) - (18628 / 1000 : ℝ) * t ≤
      chromaticNumberNat (G.induce ((E.footprintᶜ : Finset V) : Set V)) :=
  history_deletion_of_tips H hF ha E norinPostle_verified smallGraphChoosable_verified ht hno hat hn

end HadwigerConstant.History
