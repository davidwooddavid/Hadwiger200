import HadwigerConstant.Probability.FiniteUnion

/-!
# Expected intersections with a finite random vertex set

The localisation argument applies the single-vertex survival probability
to every fixed separator and every small fixed leaf. No independence of
vertex survival events is needed for this expectation calculation.
-/

namespace HadwigerConstant.Probability

open scoped BigOperators Classical

noncomputable section

universe u

variable {V : Type u} [Fintype V] [DecidableEq V]

/-- The expected number of surviving vertices in a fixed set is bounded
by its order times a common bound on individual survival probabilities. -/
theorem expect_card_inter_le (P : PMF (Finset V)) (X : Finset V) (p : ℝ)
    (hp : ∀ v ∈ X, (P.toOuterMeasure {W | v ∈ W}).toReal ≤ p) :
    expect P (fun W => ((X ∩ W).card : ℝ)) ≤ (X.card : ℝ) * p := by
  have hcard (W : Finset V) : ((X ∩ W).card : ℝ) = ∑ v ∈ X, if v ∈ W then 1 else 0 := by
    simpa only [Finset.filter_mem_eq_inter] using
      (Finset.natCast_card_filter (R := ℝ) (fun v => v ∈ W) X)
  have hfun : (fun W => ((X ∩ W).card : ℝ)) =
      (fun W => ∑ v ∈ X, if v ∈ W then (1 : ℝ) else 0) := funext hcard
  rw [hfun, expect]
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  change (∑ v ∈ X, expect P (fun W => if v ∈ W then (1 : ℝ) else 0)) ≤ _
  calc
    _ = ∑ v ∈ X, (P.toOuterMeasure {W | v ∈ W}).toReal := by
      apply Finset.sum_congr rfl
      intro v _
      refine Eq.trans ?_ (expect_indicator P {W | v ∈ W})
      congr 1
      funext W
      by_cases hv : v ∈ W <;> simp [hv]
    _ ≤ ∑ _v ∈ X, p := Finset.sum_le_sum (fun v hv => hp v hv)
    _ = _ := by simp

end

end HadwigerConstant.Probability
