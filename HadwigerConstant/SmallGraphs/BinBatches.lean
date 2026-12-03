import HadwigerConstant.Arithmetic.SmallGraphBins
import HadwigerConstant.SmallGraphs.BinEligibility

/-! # The actual disjoint thinning and cleanup batches -/

namespace HadwigerConstant.SmallGraphs
open Arithmetic.SmallGraphBins Arithmetic.SmallGraphStageParameters
open Arithmetic.SmallGraphCoefficient Probability Graph
open scoped BigOperators Classical
noncomputable section

/-- Each stage has its own bins, and the cleanup bins form one further batch. -/
abbrev SmallGraphBin (M t : ℕ) := (Σ j : Fin M, Fin (stageN j t)) ⊕ Fin (200*t)

/-- The bins in one thinning stage. -/
def thinningBatch {M t : ℕ} (j : Fin M) : Finset (SmallGraphBin M t) :=
  Finset.univ.image (fun k : Fin (stageN j t) => Sum.inl ⟨j, k⟩)

/-- The separate cleanup batch. -/
def cleanupBatch (M t : ℕ) : Finset (SmallGraphBin M t) :=
  Finset.univ.image (fun k : Fin (200*t) => Sum.inr k)

/-- One index for each thinning batch and one for cleanup. -/
def smallGraphBatch {M t : ℕ} : Option (Fin M) → Finset (SmallGraphBin M t)
  | some j => thinningBatch j
  | none => cleanupBatch M t

theorem thinningBatch_card {M t : ℕ} (j : Fin M) : (thinningBatch (t := t) j).card = stageN j t := by
  rw [thinningBatch, Finset.card_image_of_injective]
  · simp
  · intro a b h
    simpa using h

theorem cleanupBatch_card (M t : ℕ) : (cleanupBatch M t).card = 200*t := by
  rw [cleanupBatch, Finset.card_image_of_injective]
  · simp
  · exact Sum.inr_injective

theorem smallGraphBin_card (M t : ℕ) : Fintype.card (SmallGraphBin M t) = totalBins M t := by
  simp only [SmallGraphBin, Fintype.card_sum, Fintype.card_sigma, Fintype.card_fin, totalBins]
  congr 1
  exact Fin.sum_univ_eq_sum_range (fun j => stageN j (t : ℝ)) M

/-- The exact bin construction meets every numerical budget used to obtain
the simultaneous eligible map of the original colours. -/
theorem smallGraphBatch_budgets {M t : ℕ} (ht : 0 < (t : ℝ))
    (hu : 740 ≤ Real.log (t : ℝ)) (hM3 : 3 ≤ M) (hMt : (M : ℝ) ≤ t)
    (hretained : ∀ j < M, (t : ℝ)/(10000*Real.log t) ≤ stageR j t) :
    0 < Fintype.card (SmallGraphBin M t) ∧
      (Fintype.card (SmallGraphBin M t) : ℝ) ≤ binDenominator*t ∧
      (Fintype.card (Option (Fin M)) : ℝ) ≤ 2*t ∧
      ∀ b : Option (Fin M),
        1000001*laterStageCoefficient*t/(10000*Real.log t) ≤ ((smallGraphBatch (t := t) b).card : ℝ) := by
  have ht1 : 1 ≤ t := by exact_mod_cast ht
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [smallGraphBin_card, totalBins]
    have htnat : 0 < t := Nat.cast_pos.mp ht
    omega
  · rw [smallGraphBin_card]
    exact totalBins_le ht (by omega) hMt
  · simp only [Fintype.card_option, Fintype.card_fin, Nat.cast_add, Nat.cast_one]
    have ht1' : (1 : ℝ) ≤ t := by exact_mod_cast ht1
    linarith
  · intro b
    cases b with
    | none =>
        simpa only [smallGraphBatch, cleanupBatch_card, Nat.cast_mul, Nat.cast_ofNat] using
          cleanup_lower_for_bins ht hu
    | some j =>
        simpa only [smallGraphBatch, thinningBatch_card] using stageN_lower_for_bins ht hu
          j (hretained j j.isLt)

end
end HadwigerConstant.SmallGraphs
