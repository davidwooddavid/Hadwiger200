import HadwigerConstant.Probability.FiniteFirstMoment
import HadwigerConstant.Combinatorics.BadPairDeletion

/-!
# The exact bad-block and bad-pair first moment

The cost is a natural count of actual unsuitable members and actual
unordered bad pairs. Its expectation follows from their native event
probabilities. Removing the charged members and endpoints leaves the
literal good pairwise-related family used by the branch construction.
-/

namespace HadwigerConstant.Probability
open Combinatorics
open scoped BigOperators Classical
noncomputable section
universe u v
variable {Ω : Type u} {I : Type v} [Fintype Ω] [Fintype I] [LinearOrder I]

def badPairCost (Good : Ω → I → Prop) (Rel : Ω → I → I → Prop) (ω : Ω) : ℕ :=
  (badMembers (Good ω)).card+(badPairs (Good ω) (Rel ω)).card

lemma expect_badPairCost_le (p : PMF Ω) (Good : Ω → I → Prop) (Rel : Ω → I → I → Prop)
    (eps eta : ℝ) (heta : 0 ≤ eta)
    (hbad : ∀ i, eventProbability p {ω | ¬Good ω i} ≤ eps)
    (hpair : ∀ i j, i ≠ j → eventProbability p {ω | Good ω i ∧ Good ω j ∧ ¬Rel ω i j} ≤ 2*eta) :
    expect p (fun ω => (badPairCost Good Rel ω : ℝ)) ≤
      (Fintype.card I : ℝ)*eps+(Fintype.card I : ℝ)^2*eta := by
  have hv : expect p (fun ω => ((badMembers (Good ω)).card : ℝ)) ≤ (Fintype.card I : ℝ)*eps := by
    unfold badMembers
    calc
      _ = ∑ i : I, eventProbability p {ω | ¬Good ω i} := by
        convert expect_filter_card p (Finset.univ : Finset I) (fun ω i => ¬Good ω i) using 1; congr!
      _ ≤ ∑ _i : I, eps := Finset.sum_le_sum (fun i _ => hbad i)
      _ = _ := by simp [nsmul_eq_mul]
  have hp : expect p (fun ω => ((badPairs (Good ω) (Rel ω)).card : ℝ)) ≤
      ((ascendingPairs (I := I)).card : ℝ)*(2*eta) := by
    unfold badPairs
    calc
      _ = ∑ ij ∈ ascendingPairs (I := I), eventProbability p
          {ω | Good ω ij.1 ∧ Good ω ij.2 ∧ ¬Rel ω ij.1 ij.2} := by
        convert expect_filter_card p (ascendingPairs (I := I))
          (fun ω ij => Good ω ij.1 ∧ Good ω ij.2 ∧ ¬Rel ω ij.1 ij.2) using 1; congr!
      _ ≤ ∑ _ij ∈ ascendingPairs (I := I), 2*eta := by
        apply Finset.sum_le_sum
        intro ij hij
        exact hpair ij.1 ij.2 (ne_of_lt (Finset.mem_filter.mp hij).2)
      _ = _ := by simp [nsmul_eq_mul]
  have hc : 2*((ascendingPairs (I := I)).card : ℝ) ≤ (Fintype.card I : ℝ)^2 := by
    exact_mod_cast (twice_ascendingPairs_card (I := I))
  have hcost : expect p (fun ω => (badPairCost Good Rel ω : ℝ)) =
      expect p (fun ω => ((badMembers (Good ω)).card : ℝ))+
        expect p (fun ω => ((badPairs (Good ω) (Rel ω)).card : ℝ)) := by
    unfold badPairCost
    simp only [Nat.cast_add]
    exact expect_add _ _ _
  rw [hcost]
  have hscaled := mul_le_mul_of_nonneg_right hc heta
  nlinarith only [hv,hp,hscaled]

lemma exists_retained_of_badPairCost_expect_lt (p : PMF Ω)
    (Good : Ω → I → Prop) (Rel : Ω → I → I → Prop)
    (hRel : ∀ ω, Std.Symm (Rel ω)) (c : ℝ)
    (h : expect p (fun ω => (badPairCost Good Rel ω : ℝ)) < c) :
    ∃ ω ∈ p.support, ∃ T : Finset I,
      (∀ i ∈ T, Good ω i) ∧ Set.Pairwise (T : Set I) (Rel ω) ∧
        Fintype.card I ≤ T.card+badPairCost Good Rel ω ∧
          (badPairCost Good Rel ω : ℝ) < c := by
  obtain ⟨ω,hω,hcost⟩ := exists_support_lt_of_expect_lt p _ c h
  refine ⟨ω,hω,retainedMembers (Good ω) (Rel ω), ?_, ?_, ?_, hcost⟩
  · exact fun _ hi => retainedMembers_good _ _ hi
  · exact retainedMembers_related _ _ (hRel ω)
  · simpa only [badPairCost, Nat.add_assoc] using retainedMembers_cost (Good ω) (Rel ω)

end
end HadwigerConstant.Probability
