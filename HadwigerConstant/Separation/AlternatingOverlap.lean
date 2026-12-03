import HadwigerConstant.Separation.Overlap
import HadwigerConstant.Arithmetic.Assembly

/-! # Both alternating types give the same ordered disjoint outputs -/

set_option autoImplicit false
namespace HadwigerConstant.Separation
open Graph
open scoped Classical
universe u
variable {V : Type u} [Fintype V] {G : SimpleGraph V}

def OutputRegions (kind : ColouringKind) (G : SimpleGraph V) (t a : ℕ)
    (k : Bool → ℕ) (E : Bool → ℝ) : Prop :=
  HasDisjointRegions kind G (k false) (k true - a)
    ((kind.value G : ℝ) - Arithmetic.Assembly.historyCoefficient * t - E false)
    ((kind.value G : ℝ) - Arithmetic.Assembly.historyCoefficient * t - E true - a)

theorem overlap_of_no_outputs (kind : ColouringKind) (t a : ℕ)
    (k : Bool → ℕ) (E : Bool → ℝ) (hak : a ≤ k true)
    (hnot : ¬ OutputRegions kind G t a k E)
    (i : Bool) (H C : Finset V)
    (hH : VertexConnected (G.induce (H : Set V)) (k i))
    (hC : VertexConnected (G.induce (C : Set V)) (k (!i)))
    (hχH : (kind.value G : ℝ) - Arithmetic.Assembly.historyCoefficient * t - E i ≤
      kind.value (G.induce (H : Set V)))
    (hχC : (kind.value G : ℝ) - Arithmetic.Assembly.historyCoefficient * t - E (!i) ≤
      kind.value (G.induce (C : Set V))) : a ≤ (C ∩ H).card := by
  cases i with
  | false =>
      have h := intersection_large_of_no_outputs kind H C hak hH hC hχH hχC hnot
      simpa only [Finset.inter_comm] using h
  | true => exact intersection_large_of_no_outputs kind C H hak hC hH hχC hχH hnot

assert_no_sorry overlap_of_no_outputs
#print axioms overlap_of_no_outputs
end HadwigerConstant.Separation
