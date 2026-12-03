import HadwigerConstant.IntermediateDensity.SampledPair
import HadwigerConstant.Probability.BadPairFirstMoment
import HadwigerConstant.Arithmetic.IntermediateDensityFailures

/-!
# The actual first-moment selection of pairwise adjacent suitable blocks

The experiment is one uniform injection into all labelled positions.
Both charges are literal finite counts. Their expectation is below.009t,
and deleting the charged members and one endpoint of each bad pair
leaves at least t suitable pairwise adjacent blocks.
-/

namespace HadwigerConstant.IntermediateDensity
open Probability Combinatorics
open Arithmetic.IntermediateDensity
open scoped BigOperators Classical
noncomputable section
universe u
variable {V : Type u} [Fintype V]
set_option maxHeartbeats 2000000

def blockCount (t : ℕ) : ℕ := ⌈(51/50 : ℝ)*t⌉₊

theorem exists_retained_suitable_blocks (G : SimpleGraph V) (t : ℕ)
    (r : Arithmetic.IntermediateDensityRow) (ht : Real.exp 11 ≤ (t : ℝ))
    (hlog : Real.log (t : ℝ) ≤ 1000)
    (hcard : blockCount t*rowB r ≤ Fintype.card V)
    (hN : (108/5 : ℝ)*Real.exp 11 ≤ Fintype.card V)
    (hbad : ∀ i : Fin (blockCount t), eventProbability
      (orderedBlockLaw (blockCount t) (rowB r) hcard)
      {e | ¬SuitableBlock G (rowAlpha r : ℝ) (blockEmbedding e i)} ≤ (213/25000 : ℝ)) :
    ∃ e : Fin (blockCount t) × Fin (rowB r) ↪ V, ∃ T : Finset (Fin (blockCount t)),
      t ≤ T.card ∧
      (∀ i ∈ T, SuitableBlock G (rowAlpha r : ℝ) (blockEmbedding e i)) ∧
      Set.Pairwise (T : Set (Fin (blockCount t))) (BlocksAdjacent G e) := by
  let q := blockCount t
  let b := rowB r
  let alpha : ℝ := rowAlpha r
  let P := orderedBlockLaw q b hcard
  let Good : (Fin q × Fin b ↪ V) → Fin q → Prop := fun e i => SuitableBlock G alpha (blockEmbedding e i)
  let Rel : (Fin q × Fin b ↪ V) → Fin q → Fin q → Prop := fun e => BlocksAdjacent G e
  let eta := Real.exp (-alpha*(b : ℝ))
  have ht0 : 0 < (t : ℝ) := (Real.exp_pos 11).trans_le ht
  have hq := branch_count_bounds t ht
  change (q : ℝ) ≤ (1021/1000 : ℝ)*t ∧ (t : ℝ) < (q : ℝ)-(9/1000 : ℝ)*t at hq
  have hpair : ∀ i j, i ≠ j → eventProbability P
      {e | Good e i ∧ Good e j ∧ ¬Rel e i j} ≤ 2*eta := by
    intro i j hij
    exact orderedBlockLaw_suitable_nonadjacent G q b hcard alpha hN
      (row_bounds r).2.2.2.1 i j hij
  have hmean := expect_badPairCost_le P Good Rel (213/25000 : ℝ) eta
    (Real.exp_pos _).le hbad hpair
  have hqeps := mul_le_mul_of_nonneg_right hq.1 (by norm_num : (0 : ℝ) ≤ 213/25000)
  have hq2 := pow_le_pow_left₀ (Nat.cast_nonneg q) hq.1 2
  have hqeta := mul_le_mul_of_nonneg_right hq2 (Real.exp_pos (-alpha*(b : ℝ))).le
  have hab : (1012 : ℝ) ≤ alpha*(b : ℝ) := by
    dsimp [alpha,b]
    exact_mod_cast (row_bounds r).2.2.2.2.2
  have hexp : (t : ℝ)*eta ≤ Real.exp (-12) := by
    calc
      _ = Real.exp (Real.log (t : ℝ))*Real.exp (-alpha*(b : ℝ)) := by
        rw [Real.exp_log ht0]
      _ = Real.exp (Real.log (t : ℝ)-alpha*(b : ℝ)) := by
        rw [← Real.exp_add]
        congr 1
        ring
      _ ≤ _ := Real.exp_le_exp.mpr (by linarith)
  have htpower := mul_le_mul_of_nonneg_left hexp ht0.le
  have hcoefficient := mul_lt_mul_of_pos_right final_expectation_coefficient ht0
  have hstrict : expect P (fun e => (badPairCost Good Rel e : ℝ)) < (9/1000 : ℝ)*t := by
    simp only [Fintype.card_fin] at hmean
    nlinarith only [hmean,hqeps,hqeta,htpower,hcoefficient]
  obtain ⟨e,_,T,hGood,hRel,hcharge,hcost⟩ :=
    exists_retained_of_badPairCost_expect_lt P Good Rel (fun e => blocksAdjacent_symmetric G e)
      ((9/1000 : ℝ)*t) hstrict
  have hchargeR : (q : ℝ) ≤ T.card+(badPairCost Good Rel e : ℝ) := by
    simpa only [Fintype.card_fin, Nat.cast_add] using (show
      (Fintype.card (Fin q) : ℝ) ≤ ((T.card+badPairCost Good Rel e : ℕ) : ℝ) by exact_mod_cast hcharge)
  have hT : t ≤ T.card := by
    have hreal : (t : ℝ) < T.card := by linarith [hq.2]
    exact_mod_cast hreal.le
  exact ⟨e,T,hT,hGood,hRel⟩

theorem exists_suitable_disjoint_embeddings_of_failure_bounds (G : SimpleGraph V) (t : ℕ)
    (r : Arithmetic.IntermediateDensityRow) (ht : Real.exp 11 ≤ (t : ℝ))
    (hlog : Real.log (t : ℝ) ≤ 1000)
    (hcard : blockCount t*rowB r ≤ Fintype.card V)
    (hN : (108/5 : ℝ)*Real.exp 11 ≤ Fintype.card V)
    (hbad : ∀ i : Fin (blockCount t), eventProbability
      (orderedBlockLaw (blockCount t) (rowB r) hcard)
      {e | ¬SuitableBlock G (rowAlpha r : ℝ) (blockEmbedding e i)} ≤ (213/25000 : ℝ)) :
    ∃ f : Fin t → (Fin (rowB r) ↪ V),
      (∀ i, SuitableBlock G (rowAlpha r : ℝ) (f i)) ∧
      Pairwise (fun i j => Disjoint (embeddingSet (f i)) (embeddingSet (f j))) ∧
      ∀ i j, i ≠ j → ∃ x ∈ embeddingSet (f i), ∃ y ∈ embeddingSet (f j), G.Adj x y := by
  obtain ⟨e,T,hT,hGood,hRel⟩ := exists_retained_suitable_blocks G t r ht hlog hcard hN hbad
  obtain ⟨a⟩ := Function.Embedding.nonempty_of_card_le (α := Fin t) (β := T)
    (by simpa only [Fintype.card_fin, Fintype.card_coe] using hT)
  let f (i : Fin t) := blockEmbedding e (a i).val
  have ha : Function.Injective (fun i => (a i).val) := Subtype.val_injective.comp a.injective
  refine ⟨f, fun i => hGood _ (a i).property, ?_, ?_⟩
  · intro i j hij
    exact blockSet_disjoint e (fun he => hij (ha he))
  · intro i j hij
    obtain ⟨x,y,hxy⟩ := hRel (a i).property (a j).property (fun he => hij (ha he))
    exact ⟨e ((a i).val,x),(mem_embeddingSet _ _).mpr ⟨x,rfl⟩,
      e ((a j).val,y),(mem_embeddingSet _ _).mpr ⟨y,rfl⟩,hxy⟩

end
end HadwigerConstant.IntermediateDensity
