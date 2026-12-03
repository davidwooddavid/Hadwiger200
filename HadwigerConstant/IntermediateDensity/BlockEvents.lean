import HadwigerConstant.IntermediateDensity.BlockFamily
import HadwigerConstant.Probability.BernoulliObservation

/-! # Exact actual event law of each labelled sampled block -/

namespace HadwigerConstant.IntermediateDensity
open Probability
open scoped Classical
noncomputable section
universe u
variable {V : Type u} [Fintype V]

lemma orderedBlockLaw_event_block {q b : ℕ} (h : q*b ≤ Fintype.card V) (i : Fin q)
    (E : Set (Fin b ↪ V)) :
    eventProbability (orderedBlockLaw q b h) {e | blockEmbedding e i ∈ E} =
      eventProbability (uniformEmbedding (I := Fin b) (by
        have hh := (Fintype.card_le_of_embedding (blockPosition (b := b) i)).trans
          (show Fintype.card (Fin q × Fin b) ≤ Fintype.card V by
            simpa only [Fintype.card_prod, Fintype.card_fin] using h)
        exact hh)) E := by
  unfold eventProbability
  change ((orderedBlockLaw q b h).toOuterMeasure ((fun e => blockEmbedding e i) ⁻¹' E)).toReal = _
  rw [← PMF.toOuterMeasure_map_apply, orderedBlockLaw_map_block]

end
end HadwigerConstant.IntermediateDensity
