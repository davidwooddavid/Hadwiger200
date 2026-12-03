import HadwigerConstant.SmallGraphs.Complement
import HadwigerConstant.Arithmetic.SmallGraphKnittingBudget
import HadwigerConstant.Knitting.PartitionKnitting
import HadwigerConstant.Graph.ClosedNeighbourhood

/-! # The complement supplies the exact knitting and neighbour budgets -/

namespace HadwigerConstant.SmallGraphs
open Graph Knitting Arithmetic.SmallGraphStageParameters Arithmetic.SmallGraphConcentration
open Arithmetic.SmallGraphLocalRates Arithmetic.SmallGraphPrivateRates
open scoped Classical
noncomputable section
universe u
variable {V : Type u} [Fintype V] (G : SimpleGraph V)

def stageAnchorCount (j t : ℕ) : ℕ := (stageD j + 1) * t

lemma five_le_labels {t : ℕ} (ht : 0 < (t : ℝ)) (hu : 740 ≤ Real.log (t : ℝ)) (j : ℕ)
    (hr : (t : ℝ) / (10000 * Real.log (t : ℝ)) ≤ stageR j t) : 5 ≤ t := by
  have h := private_rounding ht hu j hr
  have hR := stageR_le_two_mul ht j
  have hd : (0 : ℝ) ≤ stageD j := Nat.cast_nonneg _
  norm_num [deviation] at h
  have hReal : (5 : ℝ) ≤ t := by nlinarith
  exact_mod_cast hReal

/-- The source degree bound implies the complete universality threshold
on the actual induced complement, with no integer-rounding premise. -/
theorem complement_universal {t : ℕ} (ht : 0 < (t : ℝ)) (hu : 740 ≤ Real.log (t : ℝ)) (j : ℕ)
    (hr : (t : ℝ) / (10000 * Real.log (t : ℝ)) ≤ stageR j t)
    (H U : Finset V)
    (hdegree : ∀ v ∈ H, stageEta j * stageK j t ≤ (((H \ U).filter (G.Adj v)).card : ℝ))
    (hc : VertexConnected (G.induce ((H \ U : Finset V) : Set V)) (stageK j t / 5)) :
    Universal (G.induce ((H \ U : Finset V) : Set V)) (stageAnchorCount j t) t (stageD j + 1) := by
  let m := stageAnchorCount j t
  let B := 6 * m + 4 * t + 6 * (stageD j + 1) + 20
  have hBudget : (B : ℝ) ≤ stageEta j * stageK j t := by
    have h := stage_knitting_degree_budget ht hu j hr
    dsimp [B, m, stageAnchorCount]
    push_cast
    convert h using 1
  have hη := stageEta_bounds j
  have hη1 : stageEta j ≤ 1 := by
    have hδ : 0 < deviation := by norm_num [deviation]
    linarith [hη.2]
  have hK : (B : ℝ) ≤ (stageK j t : ℝ) :=
    hBudget.trans (mul_le_of_le_one_left (Nat.cast_nonneg _) hη1)
  have hKNat : B ≤ stageK j t := by exact_mod_cast hK
  have hFloor : m ≤ stageK j t / 5 := by dsimp [B] at hKNat; omega
  have ht5 := five_le_labels ht hu j hr
  have hm5 : 5 ≤ m := by
    have hM : t ≤ m := by dsimp [m, stageAnchorCount]; nlinarith [Nat.zero_le (stageD j)]
    omega
  have hs2 : 2 ≤ stageD j + 1 := by have h := stageD_pos j; omega
  let F := G.induce ((H \ U : Finset V) : Set V)
  haveI : Nonempty ((H \ U : Finset V) : Set V) :=
    Fintype.card_pos_iff.mp (lt_of_le_of_lt (Nat.zero_le _) hc.1)
  have hMinimum : B ≤ F.minDegree := by
    apply SimpleGraph.le_minDegree_of_forall_le_degree
    intro v
    have hvH : v.val ∈ H := (Finset.mem_sdiff.mp v.property).1
    have hdeg := hdegree v.val hvH
    have he : G.neighborFinset v.val ∩ (H \ U) = (H \ U).filter (G.Adj v.val) := by
      ext x
      simp only [Finset.mem_inter, SimpleGraph.mem_neighborFinset, Finset.mem_filter]
      tauto
    have hd : (F.degree v : ℝ) = (((H \ U).filter (G.Adj v.val)).card : ℝ) := by
      rw [Graph.degree_induce_finset G (H \ U) v, he]
    have hBdegree : (B : ℝ) ≤ (F.degree v : ℝ) := by rw [hd]; exact hBudget.trans hdeg
    exact_mod_cast hBdegree
  exact partition_knitting hm5 (by omega) hs2 F (hc.mono _ hFloor) hMinimum

omit [Fintype V] in
/-- Every private anchor has enough actual remaining neighbours for the
literal greedy choice of all (d+1)t distinct neighbours. -/
theorem complement_anchor_neighbours {t : ℕ} (ht : 0 < (t : ℝ)) (hu : 740 ≤ Real.log (t : ℝ)) (j : ℕ)
    (hr : (t : ℝ) / (10000 * Real.log (t : ℝ)) ≤ stageR j t) (H U : Finset V)
    (hdegree : ∀ v ∈ H, stageEta j * stageK j t ≤ (((H \ U).filter (G.Adj v)).card : ℝ)) :
    ∀ v ∈ H, stageAnchorCount j t ≤ ((H \ U).filter (G.Adj v)).card := by
  intro v hv
  have hBudget := stage_knitting_degree_budget ht hu j hr
  have hdeg := hdegree v hv
  have hm0 : (0 : ℝ) ≤ stageAnchorCount j t := Nat.cast_nonneg _
  have ht0 : (0 : ℝ) ≤ t := Nat.cast_nonneg _
  have hd0 : (0 : ℝ) ≤ stageD j := Nat.cast_nonneg _
  have hmEq : (stageAnchorCount j t : ℝ) = ((stageD j : ℝ) + 1) * t := by simp [stageAnchorCount]
  have hm : (stageAnchorCount j t : ℝ) ≤ (((H \ U).filter (G.Adj v)).card : ℝ) := by
    nlinarith
  exact_mod_cast hm

end
end HadwigerConstant.SmallGraphs
