import HadwigerConstant.Graph.ManyNeighbours
import Mathlib.Data.Nat.Choose.Cast

/-!
# The actual vertices constrained by deletion's colour reservation

The exceptional remaining vertices have at least t neighbours in the
enlarged small set Z. N* consists of their neighbours in the sparse
remainder Y. Their actual finite cardinalities give the exact number of
lower and upper constraints in paper6.7.
-/

set_option autoImplicit false
namespace HadwigerConstant.Deletion
open Graph
open scoped Classical
universe u
variable {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V)

noncomputable def deletionTargets (Z Y : Finset V) (t : ℕ) : Finset V :=
  manyNeighbourVertices (G := G) Z t \ Y

noncomputable def reservedSparse (Z Y : Finset V) (t : ℕ) : Finset V :=
  (deletionTargets G Z Y t).biUnion (fun v => Y.filter (fun w => G.Adj v w))

theorem deletionTargets_outside (Z Y : Finset V) (t : ℕ) {v : V}
    (hv : v ∈ deletionTargets G Z Y t) : v ∉ Z ∪ Y := by
  obtain ⟨hvT, hvY⟩ := Finset.mem_sdiff.mp hv
  have hvZ := (Finset.mem_sdiff.mp (Finset.mem_filter.mp hvT).1).2
  exact fun h => (Finset.mem_union.mp h).elim hvZ hvY

theorem reservedSparse_subset (Z Y : Finset V) (t : ℕ) : reservedSparse G Z Y t ⊆ Y := by
  intro w hw
  obtain ⟨v, _, hvw⟩ := Finset.mem_biUnion.mp hw
  exact (Finset.mem_filter.mp hvw).1

theorem neighbour_mem_reservedSparse (Z Y : Finset V) (t : ℕ) {v w : V}
    (hv : v ∈ deletionTargets G Z Y t) (hw : w ∈ Y) (hvw : G.Adj v w) :
    w ∈ reservedSparse G Z Y t :=
  Finset.mem_biUnion.mpr ⟨v, hv, Finset.mem_filter.mpr ⟨hw, hvw⟩⟩

theorem reservedSparse_card_bound (Z Y : Finset V) (t : ℕ) (d : ℝ)
    (hout : ∀ v ∉ Z ∪ Y, ((Y.filter (fun w => G.Adj v w)).card : ℝ) ≤ d * t) :
    ((reservedSparse G Z Y t).card : ℝ) ≤ d * t * (deletionTargets G Z Y t).card := by
  have hcard : (reservedSparse G Z Y t).card ≤
      ∑ v ∈ deletionTargets G Z Y t, (Y.filter (fun w => G.Adj v w)).card :=
    Finset.card_biUnion_le
  have hcard' : ((reservedSparse G Z Y t).card : ℝ) ≤
      ∑ v ∈ deletionTargets G Z Y t, ((Y.filter (fun w => G.Adj v w)).card : ℝ) := by
    exact_mod_cast hcard
  have hsum := Finset.sum_le_sum (fun v (hv : v ∈ deletionTargets G Z Y t) =>
    hout v (deletionTargets_outside G Z Y t hv))
  have hsum' : (∑ v ∈ deletionTargets G Z Y t, ((Y.filter (fun w => G.Adj v w)).card : ℝ)) ≤
      d * t * (deletionTargets G Z Y t).card := by
    simpa only [Finset.sum_const, nsmul_eq_mul, mul_comm] using hsum
  exact hcard'.trans hsum'

theorem deletionTargets_card_bound (Z Y : Finset V) (t : ℕ) (ht : 2 ≤ t)
    (hno : ¬ HasCliqueMinor G t) (hZ : (Z.card : ℝ) ≤ (t : ℝ) ^ (6 / 5 : ℝ)) :
    ((deletionTargets G Z Y t).card : ℝ) ≤ (t : ℝ) ^ (12 / 5 : ℝ) / 2 := by
  have hcard := (Finset.card_le_card (Finset.sdiff_subset :
    deletionTargets G Z Y t ⊆ manyNeighbourVertices (G := G) Z t)).trans
      (many_neighbours_bound (G := G) Z t ht hno)
  have hcard' : ((deletionTargets G Z Y t).card : ℝ) ≤ (Z.card.choose 2 : ℝ) := by
    exact_mod_cast hcard
  rw [Nat.cast_choose_two] at hcard'
  have hZsq := pow_le_pow_left₀ (Nat.cast_nonneg Z.card) hZ 2
  have hp : ((t : ℝ) ^ (6 / 5 : ℝ)) ^ 2 = (t : ℝ) ^ (12 / 5 : ℝ) := by
    rw [← Real.rpow_mul_natCast (Nat.cast_nonneg _) (6 / 5 : ℝ) 2]
    norm_num
  rw [hp] at hZsq
  nlinarith [show (0 : ℝ) ≤ Z.card from Nat.cast_nonneg _]

theorem deletion_constraint_count (Z Y : Finset V) (t : ℕ) (ht : 2 ≤ t)
    (hno : ¬ HasCliqueMinor G t) (d : ℝ) (hd : 0 ≤ d)
    (hZ : (Z.card : ℝ) ≤ (t : ℝ) ^ (6 / 5 : ℝ))
    (hout : ∀ v ∉ Z ∪ Y, ((Y.filter (fun w => G.Adj v w)).card : ℝ) ≤ d * t) :
    (((Z ∪ reservedSparse G Z Y t).card + (deletionTargets G Z Y t).card : ℕ) : ℝ) ≤
      (t : ℝ) ^ (6 / 5 : ℝ) + (d * t + 1) * (t : ℝ) ^ (12 / 5 : ℝ) / 2 := by
  have hI : (((Z ∪ reservedSparse G Z Y t).card : ℕ) : ℝ) ≤
      Z.card + ((reservedSparse G Z Y t).card : ℝ) := by
    exact_mod_cast Finset.card_union_le Z (reservedSparse G Z Y t)
  have hN := reservedSparse_card_bound G Z Y t d hout
  have hT := deletionTargets_card_bound G Z Y t ht hno hZ
  have hscale := mul_le_mul_of_nonneg_left hT (show 0 ≤ d * t + 1 by positivity)
  push_cast
  nlinarith

assert_no_sorry deletionTargets_outside
assert_no_sorry reservedSparse_subset
assert_no_sorry neighbour_mem_reservedSparse
assert_no_sorry reservedSparse_card_bound
assert_no_sorry deletionTargets_card_bound
assert_no_sorry deletion_constraint_count
#print axioms deletion_constraint_count
end HadwigerConstant.Deletion
