import HadwigerConstant.Probability.UniformChoice
import HadwigerConstant.Probability.BernoulliObservation

/-! # Exact event probabilities under uniform sampling from a finite set -/

namespace HadwigerConstant.Probability
open scoped Classical
noncomputable section
universe u
variable {V : Type u} [DecidableEq V]

theorem finiteUniform_subtype_event (A : Finset V) (hA : A.Nonempty) (S : Set V) :
    eventProbability (finiteUniform A (by simpa only [Fintype.card_coe] using hA.card_pos))
      (Subtype.val ⁻¹' S) = ((A.filter (fun v => v ∈ S)).card : ℝ) / A.card := by
  unfold eventProbability
  rw [← PMF.toOuterMeasure_map_apply, finiteUniform_subtype_val A hA,
    PMF.toOuterMeasure_uniformOfFinset_apply]
  simp only [ENNReal.toReal_div, ENNReal.toReal_natCast]

end
end HadwigerConstant.Probability
