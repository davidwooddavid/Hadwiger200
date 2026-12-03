import HadwigerConstant.Probability.BernoulliObservation
import HadwigerConstant.Probability.BernoulliShares
import HadwigerConstant.Probability.EventComplement
import HadwigerConstant.Probability.RandomSets
import HadwigerConstant.Probability.FiniteMapExpectations

/-! # Exact union probabilities for independent random vertex sets -/

namespace HadwigerConstant.Probability
open scoped Classical BigOperators
noncomputable section
universe u
variable {V : Type u} [Fintype V] [DecidableEq V]

/-- No independence between different vertices inside a random set is
required. Only the whole random sets are independent copies. -/
theorem iid_union_absence (p : PMF (Finset V)) (q : ℕ) (v : V) :
    ((productPMF (fun _ : Fin q => p)).toOuterMeasure
      {W | v ∉ Finset.univ.biUnion W}).toReal =
      (1 - eventProbability p {S | v ∈ S}) ^ q := by
  let bits := fun W : Fin q → Finset V => fun i => eventBit {S : Finset V | v ∈ S} (W i)
  have hmap : (productPMF (fun _ : Fin q => p)).map bits =
      reservationPMF (ι := Fin q) (eventProbability p {S | v ∈ S})
        (eventProbability_nonneg p _) (eventProbability_le_one p _) := by
    rw [productPMF_map_coordinates]
    simp only [map_eventBit, reservationPMF]
  have hbit (W : Fin q → Finset V) : successCount (bits W) = 0 ↔
      v ∉ Finset.univ.biUnion W := by
    simp [successCount, bits, eventBit, Finset.filter_eq_empty_iff]
  calc
    _ = expect (productPMF (fun _ : Fin q => p))
        (fun W => if successCount (bits W) = 0 then (1 : ℝ) else 0) := by
      rw [← expect_indicator]
      congr 1
      funext W
      simp only [Set.mem_setOf_eq, ← hbit]
    _ = expect ((productPMF (fun _ : Fin q => p)).map bits)
        (fun b => if successCount b = 0 then (1 : ℝ) else 0) := by
      convert (expect_map (productPMF (fun _ : Fin q => p)) bits
        (fun b => if successCount b = 0 then (1 : ℝ) else 0)).symm using 1
    _ = _ := by rw [hmap, expect_no_success, Fintype.card_fin]

theorem iid_union_presence (p : PMF (Finset V)) (q : ℕ) (v : V) :
    ((productPMF (fun _ : Fin q => p)).toOuterMeasure
      {W | v ∈ Finset.univ.biUnion W}).toReal =
      1 - (1 - eventProbability p {S | v ∈ S}) ^ q := by
  have h := event_complement_probability (productPMF (fun _ : Fin q => p))
    {W | v ∉ Finset.univ.biUnion W}
  have he : ({W : Fin q → Finset V | v ∉ Finset.univ.biUnion W} : Set _)ᶜ =
      {W | v ∈ Finset.univ.biUnion W} := by ext W; simp
  rw [he, iid_union_absence] at h
  exact h

/-- A uniform upper bound on union membership gives the literal expected
number of marked vertices in any fixed set. -/
theorem expect_card_inter_iid_union_le (p : PMF (Finset V)) (q : ℕ)
    (X : Finset V) (a : ℝ)
    (ha : ∀ v ∈ X, 1 - (1 - eventProbability p {S | v ∈ S}) ^ q ≤ a) :
    expect (productPMF (fun _ : Fin q => p))
      (fun W => ((X ∩ Finset.univ.biUnion W).card : ℝ)) ≤ (X.card : ℝ) * a := by
  have h := expect_card_inter_le ((productPMF (fun _ : Fin q => p)).map
    (fun W => Finset.univ.biUnion W)) X a (by
      intro v hv
      rw [PMF.toOuterMeasure_map_apply]
      exact (iid_union_presence p q v).trans_le (ha v hv))
  rw [expect_map] at h
  exact h

end
end HadwigerConstant.Probability
