import HadwigerConstant.History.TruncatedResult
import HadwigerConstant.History.InitialTrivial

/-!
# The complete history deletion statement

Both allowed final states of paper9.1 are included. The optional initial
system is actual saved minimum data, and the F=W case has an explicit
empty-system constructor. Every history size and density premise has
been proved from those data. As in6.7, the cited Norin--Postle theorem
and paper5.1 remain explicitly named inputs, rather than axioms.
-/

set_option autoImplicit false
namespace HadwigerConstant.History
open Graph Paths Deletion Arithmetic.HistoryEstimates
open scoped Classical
universe u
variable {V : Type u} [Fintype V] {G : SimpleGraph V} {t a n : ℕ}

inductive Ending (H : Sequence G t a n) : Type u
  | complete
  | truncated (first : FirstBatch G t (H.state (Fin.last n)))

namespace Ending
variable {H : Sequence G t a n}

def rounds : Ending H → ℕ
  | .complete => n
  | .truncated _ => n + 1

noncomputable def footprint : Ending H → Finset V
  | .complete => (H.state (Fin.last n)).footprint
  | .truncated B => B.minusFootprint

end Ending

theorem history_deletion (H : Sequence G t a n) (I : InitialBatch G (H.state 0))
    (ha : 1 ≤ a) (E : Ending H) (hNP : NorinPostleStatement.{u})
    (hSmall : SmallGraphChoosableStatement.{u})
    (ht : Real.exp 740 ≤ (t : ℝ)) (hno : ¬ HasCliqueMinor G t)
    (hat : a ≤ t) (hn : (E.rounds : ℝ) ≤ historyRounds (Real.log t)) :
    (listChromaticNumber G : ℝ) - (18628 / 1000 : ℝ) * t ≤
      listChromaticNumber (G.induce ((E.footprintᶜ : Finset V) : Set V)) ∧
    (chromaticNumberNat (G.induce (E.footprint : Set V)) : ℝ) ≤ (18628 / 1000 : ℝ) * t ∧
    (chromaticNumberNat G : ℝ) - (18628 / 1000 : ℝ) * t ≤
      chromaticNumberNat (G.induce ((E.footprintᶜ : Finset V) : Set V)) := by
  cases E with
  | complete => exact H.complete_history_deletion I ha hNP hSmall ht hno hat hn
  | truncated B => exact Truncated.truncated_history_deletion H I ha B hNP hSmall ht hno hat hn

theorem history_deletion_of_tips (H : Sequence G t a n) (hF : (H.state 0).footprint = (H.state 0).tips)
    (ha : 1 ≤ a) (E : Ending H) (hNP : NorinPostleStatement.{u})
    (hSmall : SmallGraphChoosableStatement.{u})
    (ht : Real.exp 740 ≤ (t : ℝ)) (hno : ¬ HasCliqueMinor G t)
    (hat : a ≤ t) (hn : (E.rounds : ℝ) ≤ historyRounds (Real.log t)) :
    (listChromaticNumber G : ℝ) - (18628 / 1000 : ℝ) * t ≤
      listChromaticNumber (G.induce ((E.footprintᶜ : Finset V) : Set V)) ∧
    (chromaticNumberNat (G.induce (E.footprint : Set V)) : ℝ) ≤ (18628 / 1000 : ℝ) * t ∧
    (chromaticNumberNat G : ℝ) - (18628 / 1000 : ℝ) * t ≤
      chromaticNumberNat (G.induce ((E.footprintᶜ : Finset V) : Set V)) :=
  history_deletion H (InitialBatch.trivial (H.state 0) hF) ha E hNP hSmall ht hno hat hn

assert_no_sorry history_deletion
assert_no_sorry history_deletion_of_tips
#print axioms history_deletion
end HadwigerConstant.History
