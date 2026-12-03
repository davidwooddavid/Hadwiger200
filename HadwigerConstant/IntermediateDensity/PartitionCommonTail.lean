import HadwigerConstant.IntermediateDensity.PartitionParameters
import HadwigerConstant.Probability.HypergeometricSubsetTail
import HadwigerConstant.Probability.UniformSubsetTransport
import HadwigerConstant.Probability.EventMonotonicity
import HadwigerConstant.Graph.ClosedNeighbourhood

/-!
# The common-neighbour bad event for the complementary random side

The complement has the exact uniform floor(n/5)-subset law. Its actual
common-neighbour mean exceeds5.39t. The sharp hypergeometric inequality
and the reserved-size upper bound give the manuscript's n/50000 rate.
-/

set_option autoImplicit false
namespace HadwigerConstant.IntermediateDensity
open Graph Probability Arithmetic.IntermediateDensity
open scoped Classical
universe u
variable {V : Type u} [Fintype V] [instV : DecidableEq V] (G : SimpleGraph V)

set_option maxHeartbeats 800000 in
theorem partition_common_failure_bound (t : ℕ) (ht : Real.exp 11 ≤ (t : ℝ))
    (hn : 27 * (t : ℝ) ≤ Fintype.card V)
    (hupper : (Fintype.card V : ℝ) ≤ 90 * t + 2)
    (v w : V) (hcommon : 27 * (t : ℝ) - 2 ≤ (commonNeighbours G v w).card) :
    let N := partitionSize (Fintype.card V)
    ∀ hN : N ≤ Fintype.card V,
      eventProbability (uniformSubset N hN)
        {S | ((commonNeighbours G v w ∩ S.valᶜ).card : ℝ) ≤ 5 * t} ≤
          Real.exp (-(1 / 50000 : ℝ) * Fintype.card V) := by
  cases Subsingleton.elim instV (Classical.typeDecidableEq V)
  letI : DecidableEq V := Classical.typeDecidableEq V
  dsimp only
  intro hN
  let n := Fintype.card V
  let N := partitionSize n
  let r := n - N
  let A := commonNeighbours G v w
  have htbig := exp_eleven_large.trans_le ht
  have ht1000 : (1000 : ℝ) ≤ t := by linarith
  have hn0 : (0 : ℝ) < n := by dsimp [n]; linarith
  have hn10 : 10 ≤ n := by
    have hreal : (10 : ℝ) ≤ n := by dsimp [n]; linarith
    exact_mod_cast hreal
  obtain ⟨hN2, hNlt, hReq, _, _⟩ := partitionSize_bounds n hn10
  have hrpos : 1 ≤ r := by dsimp [r, N]; omega
  have hrle : r ≤ Fintype.card V := Nat.sub_le _ _
  have hrReal : (r : ℝ) = (n / 5 : ℕ) := by exact_mod_cast hReq
  have hfloor : ⌊(n : ℝ) / 5⌋₊ = n / 5 := by
    simpa only [Nat.cast_ofNat] using Nat.floor_div_eq_div (K := ℝ) n 5
  have hrLower : (n : ℝ) / 5 - 1 < r := by
    have hf := Nat.lt_floor_add_one ((n : ℝ) / 5)
    rw [hfloor] at hf
    linarith
  have hrUpper0 : (r : ℝ) ≤ (n : ℝ) / 5 := by
    have hf := Nat.floor_le (show 0 ≤ (n : ℝ) / 5 by positivity)
    rw [hfloor] at hf
    linarith
  have hrUpper : (r : ℝ) ≤ (1801 / 100 : ℝ) * t :=
    reserved_order_upper _ _ _ ht1000 hupper hrUpper0
  have hbase := common_mean_margin (n : ℝ) t r ht1000 hn hrLower
  have hproduct := mul_le_mul_of_nonneg_right hcommon (Nat.cast_nonneg (α := ℝ) r)
  have hmu : (539 / 100 : ℝ) * t < (r : ℝ) * A.card / n := by
    have hmean : (27 * (t : ℝ) - 2) * r / n ≤ (r : ℝ) * A.card / n := by
      apply div_le_div_of_nonneg_right _ hn0.le
      simpa only [A, mul_comm] using hproduct
    exact hbase.trans_le hmean
  have ha : 0 ≤ (39 / 100 : ℝ) * t := by positivity
  have htail := uniformSubset_lower_tail r hrle hrpos A ((39 / 100 : ℝ) * t) ha
  have hmono := event_probability_mono (uniformSubset r hrle)
    (show {S : SizedSubset V r | ((S.val ∩ A).card : ℝ) ≤ 5 * t} ⊆
      {S | ((S.val ∩ A).card : ℝ) ≤ (r : ℝ) * A.card / n - (39 / 100 : ℝ) * t} by
        intro S hS
        dsimp only [Set.mem_setOf_eq] at hS ⊢
        linarith)
  dsimp only [n] at hmono
  simp only [eventProbability] at htail
  have hreserved := hmono.trans htail
  have hden : 0 < (1801 / 100 : ℝ) * t := by linarith
  have hrposR : (0 : ℝ) < r := by exact_mod_cast (show 0 < r by omega)
  have hrate : Real.exp (-2 * ((39 / 100 : ℝ) * t) ^ 2 / r) ≤
      Real.exp (-2 * ((39 / 100 : ℝ) * t) ^ 2 / ((1801 / 100 : ℝ) * t)) := by
    apply Real.exp_le_exp.mpr
    have hd := div_le_div_of_nonneg_left (show 0 ≤ 2 * ((39 / 100 : ℝ) * t) ^ 2 by positivity)
      hrposR hrUpper
    simpa only [neg_div, neg_mul] using neg_le_neg hd
  have hfinal := hreserved.trans (hrate.trans (common_tail_rate _ _ ht1000 hupper))
  have hcomp := uniformSubset_map_complement (V := V) N hN
  have hprob : eventProbability (uniformSubset N hN)
      {S | ((A ∩ S.valᶜ).card : ℝ) ≤ 5 * t} =
      eventProbability (uniformSubset r hrle)
        {S | ((S.val ∩ A).card : ℝ) ≤ 5 * t} := by
    rw [← hcomp, eventProbability_map]
    congr 1
    ext S
    simp [sizedSubsetComplement, Finset.inter_comm]
    congr!
  change eventProbability (uniformSubset N hN)
    {S | ((A ∩ S.valᶜ).card : ℝ) ≤ 5 * t} ≤ _
  rw [hprob]
  have hexponent : -(Fintype.card V : ℝ) / 50000 =
      -(1 / 50000 : ℝ) * Fintype.card V := by ring
  simpa only [eventProbability, hexponent] using hfinal

end HadwigerConstant.IntermediateDensity
