import HadwigerConstant.SmallGraphs.AllocationMean
import HadwigerConstant.Probability.BernoulliObservation
import HadwigerConstant.Probability.BernoulliReciprocal

/-!
# Exact private-allocation mean with one whole copy fixed

The other copies retain their full identical independent set laws. Only
their membership of the specified vertex is observed for the reciprocal
identity. No independence between different vertices of one copy is used.
-/

namespace HadwigerConstant.SmallGraphs
open Graph Probability
open scoped BigOperators Classical
noncomputable section
universe u
variable {V : Type u} [Fintype V] [DecidableEq V]

def reconstructedCopies {q : ℕ} (i : Fin q) (fixed : Finset V)
    (other : {j : Fin q // j ≠ i} → Finset V) : Fin q → Finset V :=
  (splitCoordinateEquiv (Finset V) i).symm (fixed, other)

def reciprocalRetention (q : ℕ) (p : ℝ) : ℝ := (1 - (1 - p) ^ q) / ((q : ℝ) * p)

omit [DecidableEq V] in
theorem membership_vector_law (p : PMF (Finset V)) {q : ℕ} (i : Fin q) (v : V) :
    (productPMF (fun _ : {j : Fin q // j ≠ i} => p)).map
      (fun other j => eventBit {S : Finset V | v ∈ S} (other j)) =
    reservationPMF (ι := {j : Fin q // j ≠ i}) (eventProbability p {S | v ∈ S})
      (eventProbability_nonneg p _) (eventProbability_le_one p _) := by
  rw [productPMF_map_coordinates]
  simp only [map_eventBit, reservationPMF]

omit [Fintype V] in
/-- One specified present copy contributes one to the actual containing
count. All other containing indicators keep their original copy law. -/
theorem eligible_count_reconstructed {q : ℕ} (i : Fin q) (fixed : Finset V)
    (other : {j : Fin q // j ≠ i} → Finset V) (v : V) (hv : v ∈ fixed) :
    ((eligibleCopies Finset.univ (reconstructedCopies i fixed other) v).card : ℝ) =
      1 + (successCount (fun j => eventBit {S : Finset V | v ∈ S} (other j)) : ℝ) := by
  let bits : Fin q → Bool := fun j => eventBit {S : Finset V | v ∈ S}
    (reconstructedCopies i fixed other j)
  have hbits : bits = (splitCoordinateEquiv Bool i).symm
      (true, fun j => eventBit {S : Finset V | v ∈ S} (other j)) := by
    funext j
    by_cases hji : j = i
    · subst j
      simp [bits, reconstructedCopies, splitCoordinateEquiv, eventBit, hv]
    · simp [bits, reconstructedCopies, splitCoordinateEquiv, eventBit, hji]
  have hcard : (eligibleCopies Finset.univ (reconstructedCopies i fixed other) v).card = successCount bits := by
    simp [eligibleCopies, successCount, bits, eventBit]
  rw [hcard, hbits, successCount_split]
  simp [trial]

/-- The full native conditional allocation mean. The fixed set is any
positive-probability value of one whole copy. The chosen weighting may
depend on that fixed set, but on none of the remaining copies or seeds. -/
theorem conditional_allocation_mean (p : PMF (Finset V)) {q : ℕ} (i : Fin q)
    (fixed : Finset V) (hfixed : p fixed ≠ 0) (w : V → ℝ) :
    expect (pairPMF (productPMF (fun _ : {j : Fin q // j ≠ i} => p)) (seedLaw V q))
      (fun a => allocationWeight Finset.univ (reconstructedCopies i fixed a.1) i w a.2) =
    ∑ v ∈ fixed, w v * reciprocalRetention q (eventProbability p {S | v ∈ S}) := by
  rw [expect_pairPMF]
  have hseed : (fun other : {j : Fin q // j ≠ i} → Finset V =>
      expect (seedLaw V q) (fun seeds =>
        allocationWeight Finset.univ (reconstructedCopies i fixed other) i w seeds)) =
      (fun other => ∑ v ∈ fixed, w v /
        ((eligibleCopies Finset.univ (reconstructedCopies i fixed other) v).card : ℝ)) := by
    funext other
    rw [allocationWeight_seed_mean]
    have hfixedSet : reconstructedCopies i fixed other i = fixed := by
      simp [reconstructedCopies, splitCoordinateEquiv]
    rw [hfixedSet]
  rw [hseed, expect_finset_sum]
  apply Finset.sum_congr rfl
  intro v hv
  let bit := eventBit {S : Finset V | v ∈ S}
  let pi := eventProbability p {S : Finset V | v ∈ S}
  let others := productPMF (fun _ : {j : Fin q // j ≠ i} => p)
  have hpi : 0 < pi := eventProbability_pos_of_mem p {S : Finset V | v ∈ S} fixed hfixed hv
  have hfun : (fun other : {j : Fin q // j ≠ i} → Finset V =>
      w v / ((eligibleCopies Finset.univ (reconstructedCopies i fixed other) v).card : ℝ)) =
      (fun other => w v * reciprocalOtherCount i (fun j => bit (other j))) := by
    funext other
    rw [eligible_count_reconstructed i fixed other v hv]
    simp only [reciprocalOtherCount, bit, div_eq_mul_inv, one_mul]
  rw [hfun, expect_const_mul]
  have hmean : expect others (fun other => reciprocalOtherCount i (fun j => bit (other j))) =
      reciprocalRetention q pi := by
    have h := membership_vector_law p i v
    have he := congrArg (fun P => expect P (reciprocalOtherCount i)) h
    rw [expect_map] at he
    rw [he]
    have hrecip := expect_reciprocalOtherCount pi hpi (eventProbability_le_one p _) i
    simpa only [Fintype.card_fin, reciprocalRetention] using hrecip
  rw [hmean]

end
end HadwigerConstant.SmallGraphs
