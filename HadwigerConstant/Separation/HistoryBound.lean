import HadwigerConstant.Separation.ExtractionBound
import HadwigerConstant.History.SequenceConstructors

/-!
# Applying the same history loss to both colouring parameters

The next region is extracted only after the current first system has
been saved. The truncated history theorem supplies the loss in either
parameter. The resulting region is disjoint from the actual first
snapshot and retains the paper's stated numerical lower bound.
-/

set_option autoImplicit false
namespace HadwigerConstant.Separation
open Graph History Paths
open scoped Classical
universe u
variable {V : Type u} [Fintype V] {G : SimpleGraph V} {t a n : ℕ}

namespace ColouringKind

theorem history_loss (kind : ColouringKind) (H : Sequence G t a n) (I : InitialBatch G (H.state 0))
    (ha : 1 ≤ a) (E : Ending H) (hNP : Deletion.NorinPostleStatement.{u})
    (hSmall : Deletion.SmallGraphChoosableStatement.{u})
    (ht : Real.exp 740 ≤ (t : ℝ)) (hno : ¬ HasCliqueMinor G t) (hat : a ≤ t)
    (hn : (E.rounds : ℝ) ≤ Arithmetic.HistoryEstimates.historyRounds (Real.log t)) :
    (kind.value G : ℝ) - (18628 / 1000 : ℝ) * t ≤ kind.value (G.induce ((E.footprintᶜ : Finset V) : Set V)) := by
  have h := history_deletion H I ha E hNP hSmall ht hno hat hn
  cases kind with
  | ordinary => exact h.2.2
  | list => exact h.1

end ColouringKind

theorem extract_next_region (kind : ColouringKind) (H : Sequence G t a n)
    (I : InitialBatch G (H.state 0)) (ha : 1 ≤ a) (B : FirstBatch G t (H.state (Fin.last n)))
    (hNP : Deletion.NorinPostleStatement.{u}) (hSmall : Deletion.SmallGraphChoosableStatement.{u})
    (ht : Real.exp 740 ≤ (t : ℝ)) (hno : ¬ HasCliqueMinor G t) (hat : a ≤ t)
    (hn : ((n + 1 : ℕ) : ℝ) ≤ Arithmetic.HistoryEstimates.historyRounds (Real.log t))
    {k : ℕ} {E τ : ℝ} (hExtract : ExtractionBound G kind k E τ)
    (hτ : τ ≤ (kind.value G : ℝ) - (18628 / 1000 : ℝ) * t) :
    ∃ C : Finset V, Disjoint C B.minusFootprint ∧ VertexConnected (G.induce (C : Set V)) k ∧
      (kind.value G : ℝ) - (18628 / 1000 : ℝ) * t - E ≤ kind.value (G.induce (C : Set V)) := by
  have hLoss := kind.history_loss H I ha (.truncated B) hNP hSmall ht hno hat hn
  change (kind.value G : ℝ) - (18628 / 1000 : ℝ) * t ≤
    kind.value (G.induce ((B.minusFootprintᶜ : Finset V) : Set V)) at hLoss
  obtain ⟨C, hCdisj, hCconn, hCvalue⟩ := hExtract.after_deletion B.minusFootprint (hτ.trans hLoss)
  exact ⟨C, hCdisj, hCconn, by linarith⟩

assert_no_sorry ColouringKind.history_loss
assert_no_sorry extract_next_region
#print axioms extract_next_region
end HadwigerConstant.Separation
