import HadwigerConstant.Districts.Accounting

/-! # Preservation of the exact weighted-extraction accounting invariant -/

set_option autoImplicit false
namespace HadwigerConstant.Districts.Weighted.Accounting
open Graph
open scoped Classical
universe u
variable {V : Type u} [Fintype V] {G : SimpleGraph V} {a t Q : ℝ} {S : State G}

noncomputable def low (C : Accounting a t Q S) (v : S.originals)
    (hdegree : (S.graph.degree (Sum.inr v) : ℝ) < a * t) :
    Accounting a t Q (S.deleteOriginal v) where
  Y := C.Y
  Z := insert v.val C.Z
  partition := C.partition.delete_right v
  weight := C.weight
  loss := C.loss
  lowLoss := C.lowLoss + (S.graph.degree (Sum.inr v) : ℝ)
  crowdedLoss := C.crowdedLoss
  weight_lower := C.weight_lower
  weight_upper := C.weight_upper
  loss_upper := C.loss_upper
  low_bound := by
    have hv : v.val ∉ C.Z := fun h => C.partition.not_mem_deleted v (Finset.mem_union_right _ h)
    rw [Finset.card_insert_of_notMem hv, Nat.cast_add, Nat.cast_one]
    have hc := C.low_bound
    nlinarith
  crowded_bound := C.crowded_bound
  telescopes := by
    have he : (edgeCount (S.deleteOriginal v).graph : ℝ) + S.graph.degree (Sum.inr v) = edgeCount S.graph :=
      by exact_mod_cast S.deleteOriginal_edgeCount v
    have hc := C.telescopes
    change (edgeCount (S.deleteOriginal v).graph : ℝ) + (∑ A ∈ S.blocks, C.loss A) +
      (C.lowLoss + (S.graph.degree (Sum.inr v) : ℝ)) + C.crowdedLoss = edgeCount G
    linarith

noncomputable def crowded (C : Accounting a t Q S) (v : S.originals)
    (hdegree : (S.graph.degree (Sum.inr v) : ℝ) ≤ a * (contractedNeighbors S v).card) :
    Accounting a t Q (S.deleteOriginal v) where
  Y := insert v.val C.Y
  Z := C.Z
  partition := C.partition.delete_left v
  weight := C.weight
  loss := C.loss
  lowLoss := C.lowLoss
  crowdedLoss := C.crowdedLoss + (S.graph.degree (Sum.inr v) : ℝ)
  weight_lower := C.weight_lower
  weight_upper := C.weight_upper
  loss_upper := C.loss_upper
  low_bound := C.low_bound
  crowded_bound := by
    have hv : v.val ∉ C.Y := fun h => C.partition.not_mem_deleted v (Finset.mem_union_left _ h)
    change C.crowdedLoss + (S.graph.degree (Sum.inr v) : ℝ) ≤
      a * (blockIncidence (G := G) S.blocks (insert v.val C.Y) : ℝ)
    rw [blockIncidence_insert _ _ _ hv, Nat.cast_add]
    rw [S.contractedNeighbors_original_count v] at hdegree
    have hc := C.crowded_bound
    nlinarith
  telescopes := by
    have he : (edgeCount (S.deleteOriginal v).graph : ℝ) + S.graph.degree (Sum.inr v) = edgeCount S.graph :=
      by exact_mod_cast S.deleteOriginal_edgeCount v
    have hc := C.telescopes
    change (edgeCount (S.deleteOriginal v).graph : ℝ) + (∑ A ∈ S.blocks, C.loss A) +
      C.lowLoss + (C.crowdedLoss + (S.graph.degree (Sum.inr v) : ℝ)) = edgeCount G
    linarith

noncomputable def contract (C : Accounting a t Q S) (ha : 0 ≤ a) (A : Finset V)
    (hA : A.Nonempty) (hAO : A ⊆ S.originals) (hconn : (G.induce (A : Set V)).Connected)
    (hweight : Q ≤ degreeWeight S.graph (S.originalSet A))
    (hloss : contractionCost S A hAO hconn ≤ a * t * ((A.card : ℝ) - 1) +
      degreeWeight S.graph (S.originalSet A) / a) :
    Accounting a t Q (S.contractOriginals A hAO hconn) where
  Y := C.Y
  Z := C.Z
  partition := C.partition.contract A hAO hconn
  weight := Function.update C.weight A (degreeWeight S.graph (S.originalSet A))
  loss := Function.update C.loss A (contractionCost S A hAO hconn)
  lowLoss := C.lowLoss
  crowdedLoss := C.crowdedLoss
  weight_lower := by
    intro B hB
    rcases Finset.mem_insert.mp hB with rfl | hB
    · simpa only [Function.update_self] using hweight
    · have hne : B ≠ A := fun he => S.new_block_not_mem A hA hAO (he ▸ hB)
      simpa only [Function.update_of_ne hne] using C.weight_lower B hB
  weight_upper := by
    intro B hB
    rcases Finset.mem_insert.mp hB with rfl | hB
    · simpa only [Function.update_self] using S.originalSet_weight_le B hAO
    · have hne : B ≠ A := fun he => S.new_block_not_mem A hA hAO (he ▸ hB)
      simpa only [Function.update_of_ne hne] using C.weight_upper B hB
  loss_upper := by
    intro B hB
    rcases Finset.mem_insert.mp hB with rfl | hB
    · simpa only [Function.update_self] using hloss
    · have hne : B ≠ A := fun he => S.new_block_not_mem A hA hAO (he ▸ hB)
      simpa only [Function.update_of_ne hne] using C.loss_upper B hB
  low_bound := C.low_bound
  crowded_bound := by
    have hm := blockIncidence_mono (G := G) (Finset.subset_insert A S.blocks) C.Y
    have hm' : (blockIncidence (G := G) S.blocks C.Y : ℝ) ≤
        blockIncidence (G := G) (insert A S.blocks) C.Y := by exact_mod_cast hm
    exact C.crowded_bound.trans (mul_le_mul_of_nonneg_left hm' ha)
  telescopes := by
    have hs : (∑ B ∈ insert A S.blocks, Function.update C.loss A (contractionCost S A hAO hconn) B) =
        contractionCost S A hAO hconn + ∑ B ∈ S.blocks, C.loss B := by
      rw [Finset.sum_insert (S.new_block_not_mem A hA hAO), Function.update_self]
      congr 1
      apply Finset.sum_congr rfl
      intro B hB
      have hne : B ≠ A := fun he => S.new_block_not_mem A hA hAO (he ▸ hB)
      exact Function.update_of_ne hne _ _
    change (edgeCount (S.contractOriginals A hAO hconn).graph : ℝ) +
      (∑ B ∈ insert A S.blocks, Function.update C.loss A (contractionCost S A hAO hconn) B) +
      C.lowLoss + C.crowdedLoss = edgeCount G
    rw [hs]
    have hc := C.telescopes
    unfold contractionCost
    linarith

/-- Every actual process trace has the literal partition and edge-loss data. -/
theorem exists_of_trace (ha : 0 ≤ a) {T : State G}
    (h : Relation.ReflTransGen (Step a t Q) (State.initial G) T) :
    Nonempty (Accounting a t Q T) := by
  induction h with
  | refl => exact ⟨initial⟩
  | @tail S T hST hstep ih =>
    obtain ⟨C⟩ := ih
    cases hstep with
    | low v hd => exact ⟨C.low v hd⟩
    | crowded v hd => exact ⟨C.crowded v hd⟩
    | contract A hA hAO hconn hw hl => exact ⟨C.contract ha A hA hAO hconn hw hl⟩

end HadwigerConstant.Districts.Weighted.Accounting
