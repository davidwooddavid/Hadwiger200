import HadwigerConstant.Districts.BlockIncidence
import HadwigerConstant.Districts.StateDeletion

/-!
# Literal loss accounting along the weighted contraction process

Each block remembers its actual birth weight and edge loss. The two
kinds of deleted original vertices have separate accumulated losses.
All quantities are produced by the operations, and their sum telescopes
to the initial actual graph edge count.
-/

set_option autoImplicit false
namespace HadwigerConstant.Districts.Weighted
open Graph
open scoped Classical
universe u
variable {V : Type u} [Fintype V] {G : SimpleGraph V}

structure Accounting (a t Q : ℝ) (S : State G) where
  Y : Finset V
  Z : Finset V
  partition : UsedPartition S Y Z
  weight : Finset V → ℝ
  loss : Finset V → ℝ
  lowLoss : ℝ
  crowdedLoss : ℝ
  weight_lower : ∀ A ∈ S.blocks, Q ≤ weight A
  weight_upper : ∀ A ∈ S.blocks, weight A ≤ degreeWeight G A
  loss_upper : ∀ A ∈ S.blocks, loss A ≤ a * t * ((A.card : ℝ) - 1) + weight A / a
  low_bound : lowLoss ≤ a * t * Z.card
  crowded_bound : crowdedLoss ≤ a * (blockIncidence (G := G) S.blocks Y : ℝ)
  telescopes : (edgeCount S.graph : ℝ) + (∑ A ∈ S.blocks, loss A) +
    lowLoss + crowdedLoss = edgeCount G

namespace Accounting
variable {a t Q : ℝ} {S : State G}

noncomputable def initial : Accounting a t Q (State.initial G) where
  Y := ∅
  Z := ∅
  partition := UsedPartition.initial
  weight := fun _ => 0
  loss := fun _ => 0
  lowLoss := 0
  crowdedLoss := 0
  weight_lower := by intro A hA; exact (Finset.notMem_empty _ hA).elim
  weight_upper := by intro A hA; exact (Finset.notMem_empty _ hA).elim
  loss_upper := by intro A hA; exact (Finset.notMem_empty _ hA).elim
  low_bound := by simp
  crowded_bound := by simp [blockIncidence]
  telescopes := by
    change (edgeCount (State.initial G).graph : ℝ) + 0 + 0 + 0 = edgeCount G
    rw [State.initial_edgeCount]
    ring

lemma weight_sum_upper (C : Accounting a t Q S) :
    (∑ A ∈ S.blocks, C.weight A) ≤ 2 * (edgeCount G : ℝ) := by
  exact (Finset.sum_le_sum C.weight_upper).trans S.block_weight_total

lemma block_mass (C : Accounting a t Q S) :
    (S.blocks.card : ℝ) * Q ≤ 2 * (edgeCount G : ℝ) := by
  have hl : (S.blocks.card : ℝ) * Q ≤ ∑ A ∈ S.blocks, C.weight A := by
    calc
      (S.blocks.card : ℝ) * Q = ∑ _A ∈ S.blocks, Q := by simp
      _ ≤ _ := Finset.sum_le_sum C.weight_lower
  exact hl.trans C.weight_sum_upper

lemma loss_sum_upper (C : Accounting a t Q S) (ha : 0 < a) :
    (∑ A ∈ S.blocks, C.loss A) ≤
      a * t * ((∑ A ∈ S.blocks, (A.card : ℝ)) - S.blocks.card) + 2 * (edgeCount G : ℝ) / a := by
  have hs := Finset.sum_le_sum C.loss_upper
  have heq : (∑ A ∈ S.blocks, (a * t * ((A.card : ℝ) - 1) + C.weight A / a)) =
      a * t * ((∑ A ∈ S.blocks, (A.card : ℝ)) - S.blocks.card) + (∑ A ∈ S.blocks, C.weight A) / a := by
    simp only [Finset.sum_add_distrib, Finset.sum_div, ← Finset.mul_sum, Finset.sum_sub_distrib]
    simp
  rw [heq] at hs
  exact hs.trans (add_le_add (le_refl _) ((div_le_div_iff_of_pos_right ha).mpr C.weight_sum_upper))

end Accounting
end HadwigerConstant.Districts.Weighted
