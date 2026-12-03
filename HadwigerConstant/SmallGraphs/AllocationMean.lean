import HadwigerConstant.SmallGraphs.PrivateSets
import HadwigerConstant.Probability.BernoulliProduct

/-! # Exact allocation means with the containing copies fixed -/

namespace HadwigerConstant.SmallGraphs
open Graph Probability
open scoped BigOperators Classical
noncomputable section
universe u
variable {V : Type u} [Fintype V] [DecidableEq V]

omit [Fintype V] in
/-- A specified eligible copy gets exactly its uniform share of a
vertex, under the actual allocation-seed law. -/
theorem chooseCopy_indicator_mean {q : ℕ} (C : Finset (Fin q)) (W : Fin q → Finset V)
    (v : V) (i : Fin q) (hi : i ∈ eligibleCopies C W v) :
    expect (allocationSeedLaw q) (fun seed => if chooseCopy C W v seed = some i then 1 else 0) =
      1 / ((eligibleCopies C W v).card : ℝ) := by
  have hnonempty : (eligibleCopies C W v).Nonempty := ⟨i, hi⟩
  have h := expect_eq_value (allocationSeedLaw q) (chooseCopy C W v) (some i)
  rw [chooseCopy_law_of_nonempty C W v hnonempty] at h
  have hmass : ((PMF.uniformOfFinset (eligibleCopies C W v) hnonempty).map some) (some i) =
      PMF.uniformOfFinset (eligibleCopies C W v) hnonempty i := by
    simp [PMF.map_apply]
  rw [hmass, PMF.uniformOfFinset_apply] at h
  have heq : (fun seed : AllocationSeed q => if chooseCopy C W v seed = some i then (1 : ℝ) else 0) =
      (fun seed => @ite ℝ (chooseCopy C W v seed = some i)
        (Classical.propDecidable _) 1 0) := by
    funext seed
    split_ifs <;> rfl
  rw [heq]
  simpa [hi] using h

/-- The actual seed-product contribution of one eligible vertex has
mean equal to its fixed weight divided by the containing-copy count. -/
theorem allocationContribution_mean {q : ℕ} (C : Finset (Fin q)) (W : Fin q → Finset V)
    (i : Fin q) (w : V → ℝ) (v : V) (hi : i ∈ eligibleCopies C W v) :
    expect (seedLaw V q) (fun seeds => allocationContribution C W i w seeds v) =
      w v / ((eligibleCopies C W v).card : ℝ) := by
  have hpoint : (fun seed : AllocationSeed q =>
      if chooseCopy C W v seed = some i then w v else 0) =
      (fun seed => w v * (if chooseCopy C W v seed = some i then 1 else 0)) := by
    funext seed
    split_ifs <;> simp
  change expect (productPMF (fun _ : V => allocationSeedLaw q))
    (fun seeds => if chooseCopy C W v (seeds v) = some i then w v else 0) = _
  rw [expect_productPMF_coordinate (fun _ : V => allocationSeedLaw q) v
    (fun seed => if chooseCopy C W v seed = some i then w v else 0), hpoint,
    expect_const_mul, chooseCopy_indicator_mean C W v i hi]
  ring

omit [Fintype V] in
/-- Vertices outside the specified copy contribute identically zero,
before any averaging or concentration is applied. -/
theorem allocationContribution_off_copy {q : ℕ} (C : Finset (Fin q))
    (W : Fin q → Finset V) (i : Fin q) (w : V → ℝ) (v : V) (hv : v ∉ W i)
    (seeds : Seeds V q) : allocationContribution C W i w seeds v = 0 := by
  have hnot : chooseCopy C W v (seeds v) ≠ some i :=
    fun h => hv (chosen_copy_mem C W v (seeds v) i h).2
  simp only [allocationContribution, if_neg hnot]

/-- Averaging only over the actual independent allocation seeds gives
the exact weighted sum of reciprocal containing-copy counts. -/
theorem allocationWeight_seed_mean {q : ℕ} (W : Fin q → Finset V) (i : Fin q) (w : V → ℝ) :
    expect (seedLaw V q) (allocationWeight Finset.univ W i w) =
      ∑ v ∈ W i, w v / ((eligibleCopies Finset.univ W v).card : ℝ) := by
  change expect (seedLaw V q) (fun seeds => ∑ v, allocationContribution Finset.univ W i w seeds v) = _
  rw [expect_finset_sum]
  have hsum : (∑ v ∈ W i, expect (seedLaw V q)
      (fun seeds => allocationContribution Finset.univ W i w seeds v)) =
      ∑ v : V, expect (seedLaw V q) (fun seeds => allocationContribution Finset.univ W i w seeds v) := by
    apply Finset.sum_subset (Finset.subset_univ _)
    intro v _ hv
    have hz : (fun seeds : Seeds V q => allocationContribution Finset.univ W i w seeds v) = fun _ => 0 := by
      funext seeds
      exact allocationContribution_off_copy Finset.univ W i w v hv seeds
    rw [hz, expect_const]
  rw [← hsum]
  apply Finset.sum_congr rfl
  intro v hv
  exact allocationContribution_mean Finset.univ W i w v (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩)

end
end HadwigerConstant.SmallGraphs
