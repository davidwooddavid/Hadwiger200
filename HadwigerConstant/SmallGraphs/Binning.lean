import HadwigerConstant.Probability.BinConcentration
import HadwigerConstant.Probability.FiniteUnion
import HadwigerConstant.Graph.ListColoring

/-!
# Simultaneous eligibility and the final bin colouring

The first theorem samples the image of each original colour independently.
The final theorem gives each vertex a list colour in its recorded bin and
proves properness because every recorded-bin fibre is independent.
-/

namespace HadwigerConstant.SmallGraphs
open Graph Probability
open scoped BigOperators Classical
noncomputable section
universe u v w z

/-- An actual map of the original colours to bins satisfies every vertex's
coverage requirement in every batch when the literal summed failure bound is
less than one. The colours shared by different lists retain one common image. -/
theorem exists_bin_assignment_eligible
    {V : Type u} {C : Type v} {B : Type w} {T : Type z}
    [Fintype V] [Fintype C] [Fintype B] [Fintype T]
    [DecidableEq C] [DecidableEq B]
    (hB : 0 < Fintype.card B) (L : V → Finset C) (batch : T → Finset B)
    (φ γ : ℝ) (hγ : 0 ≤ γ)
    (hmean : ∀ v b, (1 / φ + γ) * (batch b).card ≤
      expect (binAssignmentLaw (C := C) hB) (occupiedBinCount (L v) (batch b)))
    (hfailure : (∑ vb : V × T, 2 * Real.exp
      (-(γ * (batch vb.2).card)^2 / (2 * ((L vb.1).card : ℝ)))) < 1) :
    ∃ f : C → B, ∀ v b, ((batch b).card : ℝ) / φ ≤ occupiedBinCount (L v) (batch b) f := by
  let Good (vb : V × T) (f : C → B) :=
    ((batch vb.2).card : ℝ) / φ ≤ occupiedBinCount (L vb.1) (batch vb.2) f
  have hbound (vb : V × T) :
      ((binAssignmentLaw (C := C) hB).toOuterMeasure {f | ¬ Good vb f}).toReal ≤
        2 * Real.exp (-(γ * (batch vb.2).card)^2 / (2 * ((L vb.1).card : ℝ))) := by
    simpa only [Good, not_le] using occupiedBinCount_lower_tail hB (L vb.1) (batch vb.2)
      φ γ hγ (hmean vb.1 vb.2)
  have hsum : (∑ vb : V × T,
      ((binAssignmentLaw (C := C) hB).toOuterMeasure {f | ¬ Good vb f}).toReal) < 1 :=
    (Finset.sum_le_sum (fun vb _ => hbound vb)).trans_lt hfailure
  obtain ⟨f, _, hf⟩ := exists_support_forall_of_sum_failure_lt_one
    (binAssignmentLaw (C := C) hB) Good hsum
  exact ⟨f, fun v b => hf (v, b)⟩

/-- The last paragraph of the proof of sg:small. Every vertex has a recorded
bin containing one of its list colours, and the vertices recorded in any one
bin lie in a common independent set. Choosing such list colours is proper. -/
theorem listColorable_of_independent_bins
    {V : Type u} {C : Type v} {B : Type w} [DecidableEq C]
    (G : SimpleGraph V) (L : V → Finset C) (colourBin : C → B)
    (I : B → Set V) (hI : ∀ b, G.IsIndepSet (I b))
    (hcover : ∀ v, ∃ b, v ∈ I b ∧ ∃ c ∈ L v, colourBin c = b) :
    ListColorable G L := by
  choose bin hmem colour hcolour hbin using hcover
  let c : V → C := colour
  refine ⟨SimpleGraph.Coloring.mk c ?_, hcolour⟩
  intro v w hvw heq
  have hsame : bin v = bin w := by
    calc
      bin v = colourBin (c v) := (hbin v).symm
      _ = colourBin (c w) := congrArg colourBin heq
      _ = bin w := hbin w
  have hw : w ∈ I (bin v) := hsame.symm ▸ hmem w
  exact (hI (bin v)) (hmem v) hw hvw.ne hvw

end
end HadwigerConstant.SmallGraphs
