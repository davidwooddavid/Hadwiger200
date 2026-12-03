import HadwigerConstant.SmallGraphs.NativePrivateStageTail
import HadwigerConstant.SmallGraphs.PrivateTypical
import HadwigerConstant.Probability.ConditionalAveraging
import HadwigerConstant.Probability.FiniteUnion

/-! # The full2q-event union bound for actual private fractional numbers -/

namespace HadwigerConstant.SmallGraphs
open Graph Probability
open scoped BigOperators Classical
noncomputable section
universe u
variable {V : Type u} [Fintype V] [DecidableEq V]

/-- The actual full experiment consists of independent whole surviving
copies and independent allocation seeds. -/
def privateJointLaw (P : PMF (Finset V)) (q : ℕ) : PMF ((Fin q → Finset V) × Seeds V q) :=
  pairPMF (productPMF (fun _ : Fin q => P)) (seedLaw V q)

/-- Averaging the positive-mass conditional bounds and adjoining the
non-typical events yields exactly2q times their common bound. -/
theorem private_fractional_failure_union (G : SimpleGraph V) (P : PMF (Finset V))
    (H : Finset V) (q : ℕ) (a b eps : ℝ) (heps : 0 ≤ eps)
    (hTypical : ∀ i : Fin q, ((productPMF (fun _ : Fin q => P)).toOuterMeasure
      {W | fractionalChromaticNumber (G.induce ((H ∩ W i : Finset V) : Set V)) ≤ a}).toReal ≤ eps)
    (hConditional : ∀ (i : Fin q) fixed, P fixed ≠ 0 →
      a < fractionalChromaticNumber (G.induce ((H ∩ fixed : Finset V) : Set V)) →
      ((nativeConditionalLaw P i).toOuterMeasure
        {rest | nativePrivateFractional G H i fixed rest ≤ b}).toReal ≤ eps) :
    ((privateJointLaw P q).toOuterMeasure
      {out | ∃ i, fractionalChromaticNumber
        (G.induce ((privateSet H out.1 out.2 i : Finset V) : Set V)) ≤ b}).toReal ≤
      2 * (q : ℝ) * eps := by
  let Typical := fun S => a < fractionalChromaticNumber (G.induce ((H ∩ S : Finset V) : Set V))
  let Bad := fun (i : Fin q) (out : (Fin q → Finset V) × Seeds V q) =>
    fractionalChromaticNumber (G.induce ((privateSet H out.1 out.2 i : Finset V) : Set V)) ≤ b
  have hEach (i : Fin q) : ((privateJointLaw P q).toOuterMeasure {out | Bad i out}).toReal ≤ 2 * eps := by
    have hFirst : ((privateJointLaw P q).toOuterMeasure
        {out | fractionalChromaticNumber (G.induce ((H ∩ out.1 i : Finset V) : Set V)) ≤ a}).toReal ≤ eps := by
      have h := (pair_first_event_probability (productPMF (fun _ : Fin q => P)) (seedLaw V q)
        {W | fractionalChromaticNumber (G.induce ((H ∩ W i : Finset V) : Set V)) ≤ a}).le.trans (hTypical i)
      convert h using 1 <;> rfl
    have hSecond := probability_typical_bad_le P (seedLaw V q) i Typical (Bad i) eps heps
      (fun fixed hfixed htypical => hConditional i fixed hfixed htypical)
    have hSplit : ((privateJointLaw P q).toOuterMeasure {out | Bad i out}).toReal ≤
        ((privateJointLaw P q).toOuterMeasure
          {out | fractionalChromaticNumber (G.induce ((H ∩ out.1 i : Finset V) : Set V)) ≤ a}).toReal +
        ((privateJointLaw P q).toOuterMeasure {out | Typical (out.1 i) ∧ Bad i out}).toReal := by
      rw [← expect_indicator, ← expect_indicator, ← expect_indicator, ← expect_add]
      apply expect_mono
      intro out
      by_cases ht : Typical (out.1 i)
      · have hnot : ¬ fractionalChromaticNumber (G.induce ((H ∩ out.1 i : Finset V) : Set V)) ≤ a :=
          not_le_of_gt ht
        by_cases hb : Bad i out <;> simp [ht, hb, hnot]
      · have hle : fractionalChromaticNumber (G.induce ((H ∩ out.1 i : Finset V) : Set V)) ≤ a :=
          le_of_not_gt ht
        by_cases hb : Bad i out <;> simp [ht, hb, hle]
    change ((privateJointLaw P q).toOuterMeasure {out | Typical (out.1 i) ∧ Bad i out}).toReal ≤ eps at hSecond
    linarith
  have hset : {out : (Fin q → Finset V) × Seeds V q | ∃ i, Bad i out} = ⋃ i, {out | Bad i out} := by
    ext out
    simp
  change ((privateJointLaw P q).toOuterMeasure {out | ∃ i, Bad i out}).toReal ≤ _
  rw [hset]
  have hUnion := finite_union_probability_le (privateJointLaw P q) (fun i => {out | Bad i out})
  have hSum := Finset.sum_le_sum (fun (i : Fin q) (_ : i ∈ Finset.univ) => hEach i)
  have hBound := hUnion.trans hSum
  have heq : (q : ℝ) * (2 * eps) = 2 * (q : ℝ) * eps := by ring
  simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, heq] using hBound

end
end HadwigerConstant.SmallGraphs
