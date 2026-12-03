import HadwigerConstant.IntermediateDensity.PartitionEvents
import HadwigerConstant.IntermediateDensity.PartitionMeans
import HadwigerConstant.IntermediateDensity.PartitionCommonTail
import HadwigerConstant.IntermediateDensity.PartitionDegreeTail

/-!
# The complete random partition in the intermediate-density proof

The literal uniform four-fifths sample simultaneously has the prescribed
induced degree and leaves enough common neighbours for every pair in
its complement. Both failure estimates and the actual positive-probability
outcome are constructed, with no probabilistic input left as a premise.
-/

set_option autoImplicit false
namespace HadwigerConstant.IntermediateDensity
open Graph Probability Arithmetic.IntermediateDensity
open scoped Classical
universe u
variable {V : Type u} [Fintype V] [instV : DecidableEq V] (G : SimpleGraph V)

theorem exists_intermediate_partition (t : ℕ) (ht : Real.exp 11 ≤ (t : ℝ))
    (hn : 27 * (t : ℝ) ≤ Fintype.card V)
    (hupper : (Fintype.card V : ℝ) ≤ 90 * t + 2)
    (hdegree : ∀ v, ((Fintype.card V : ℝ) + 27 * t - 2) / 2 ≤ (G.degree v : ℝ)) :
    ∃ S : Finset V, S.card = partitionSize (Fintype.card V) ∧
      (∀ v : (S : Set V), rowP (rowOf (Fintype.card V) t) * S.card ≤
        ((G.induce (S : Set V)).degree v : ℝ)) ∧
      (∀ v w : V, v ≠ w → 5 * (t : ℝ) < (commonNeighbours G v w ∩ Sᶜ).card) := by
  cases Subsingleton.elim instV (Classical.typeDecidableEq V)
  letI : DecidableEq V := Classical.typeDecidableEq V
  let n := Fintype.card V
  let N := partitionSize n
  let p := rowP (rowOf n t)
  have htbig := exp_eleven_large.trans_le ht
  have hn10 : 10 ≤ n := by
    have hreal : (10 : ℝ) ≤ n := by dsimp only [n]; linarith
    exact_mod_cast hreal
  have hN : N ≤ n := (partitionSize_bounds n hn10).2.1.le
  have hnLarge : 27 * Real.exp 11 ≤ (n : ℝ) := by
    have hscale := mul_le_mul_of_nonneg_left ht (by norm_num : (0 : ℝ) ≤ 27)
    exact hscale.trans hn
  have hdeg (v : V) : eventProbability (uniformSubset N hN)
      {S | v ∈ S.val ∧ ((G.neighborFinset v ∩ S.val).card : ℝ) < p * N} ≤
        Real.exp (-(1 / 50000 : ℝ) * n) :=
    partition_degree_failure_bound G t ht hn hupper v (hdegree v) hN
  have hcommon (v w : V) (_hvw : v ≠ w) : eventProbability (uniformSubset N hN)
      {S | ((commonNeighbours G v w ∩ S.valᶜ).card : ℝ) ≤ 5 * t} ≤
        Real.exp (-(1 / 50000 : ℝ) * n) :=
    partition_common_failure_bound G t ht hn hupper v w (common_neighbour_card_lower G t hdegree v w) hN
  obtain ⟨S, hS, hSDegree, hSCommon⟩ := exists_partition_of_tail_bounds G t N p hN hnLarge hdeg hcommon
  refine ⟨S, hS, ?_, hSCommon⟩
  intro v
  have hd := hSDegree v.val v.property
  rw [degree_induce_finset]
  simpa only [hS] using hd

end HadwigerConstant.IntermediateDensity
