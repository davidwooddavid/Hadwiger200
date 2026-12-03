import HadwigerConstant.Separation.MixedModelExtension
import HadwigerConstant.Separation.HistoryBound
import HadwigerConstant.Separation.Schedule
import HadwigerConstant.Separation.AlternatingOverlap
import HadwigerConstant.History.SequenceAppend

/-!
# The invariant of the actual staged separation construction

A stage stores the saved history, its exact final footprint, the current
model and its original roots, a bijection from labels to current tips,
and the current region of one of the two alternating types.
-/

set_option autoImplicit false
namespace HadwigerConstant.Separation
open Graph History
open scoped Classical
universe u
variable {V : Type u} [Fintype V]

def EntryCondition (G : SimpleGraph V) (kind : ColouringKind) (t a : ℕ) (E τ : Bool → ℝ) : Prop :=
  ∀ i, Arithmetic.Assembly.historyCoefficient * t + E i + a + (52001 / 1000 : ℝ) * t ≤
      (kind.value G : ℝ) ∧
    Arithmetic.Assembly.historyCoefficient * t + τ i ≤ (kind.value G : ℝ)

structure Stage (G : SimpleGraph V) (kind : ColouringKind) (t a : ℕ)
    (k : Bool → ℕ) (E : Bool → ℝ) (S : Schedule a t) (roots : Fin a → V) (n : ℕ) where
  current : FootprintState V a
  history : Sequence G t a n
  initial : InitialBatch G (history.state 0)
  final : history.state (Fin.last n) = current
  model : MinorModel G (S.processed n)
  originalRoots : model.RootedAt roots
  tips : Fin a ≃ current.tips
  tipRoots : model.RootedAt (fun i => (tips i).val)
  within : ∀ i, model.branch i ⊆ (current.footprint : Set V)
  regionType : Bool
  region : Finset V
  regionConnected : VertexConnected (G.induce (region : Set V)) (k regionType)
  regionColours : (kind.value G : ℝ) - Arithmetic.Assembly.historyCoefficient * t - E regionType ≤
    kind.value (G.induce (region : Set V))
  regionIntersection : region ∩ current.footprint = current.tips

end HadwigerConstant.Separation
