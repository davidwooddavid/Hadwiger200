import HadwigerConstant.Flows.ResidualDifference

/-!
# Zero-cost support circulations

For a minimum augmentation with nonnegative used-arc costs, every
supported integral circulation has cost zero. Subtracting such a
circulation preserves its balance, capacity feasibility and cost. A
directed support cycle is a special case, without any simplicity or
parallel-arc convention being hidden in the statement.
-/

set_option autoImplicit false

namespace HadwigerConstant.Flows.Network

open scoped Classical

universe u v
variable {N : Type u} {E : Type v} [Fintype N] [Fintype E]
variable (net : Network N E) {f : E → ℕ} (C : net.ResidualPotential f)

include C in
theorem ResidualPotential.supported_circulation_zero_cost
    (hc : ∀ e, 0 < f e → 0 ≤ net.cost e) (c : E → ℕ)
    (hle : ∀ e, c e ≤ f e) (hbalance : ∀ x, net.divergence c x = 0) :
    net.totalCost c = 0 := by
  have hn : 0 ≤ net.totalCost c := by
    apply Finset.sum_nonneg
    intro e _
    by_cases he : c e = 0
    · simp [he]
    · exact mul_nonneg (hc e (by have h := hle e; omega)) (Nat.cast_nonneg _)
  have hu : net.totalCost c ≤
      ∑ e, (C.potential (net.head e) - C.potential (net.tail e)) * (c e : ℝ) := by
    apply Finset.sum_le_sum
    intro e _
    by_cases he : c e = 0
    · simp [he]
    · have hr := C.reverse e (show 0 < f e by have h := hle e; omega)
      apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
      linarith
  have ht : (∑ e, (C.potential (net.head e) - C.potential (net.tail e)) * (c e : ℝ)) = 0 := by
    have h := net.potential_telescope c C.potential
    simp_rw [hbalance] at h
    have hneg : (∑ e, (C.potential (net.head e) - C.potential (net.tail e)) * (c e : ℝ)) =
        -(∑ e, (C.potential (net.tail e) - C.potential (net.head e)) * (c e : ℝ)) := by
      rw [← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl
      intro e _
      ring
    rw [hneg, h]
    simp
  linarith

omit [Fintype N] in
/-- Deleting any supported circulation is precisely flow cancellation. -/
theorem delete_circulation_divergence (c : E → ℕ) (hle : ∀ e, c e ≤ f e)
    (hbalance : ∀ x, net.divergence c x = 0) (x : N) :
    net.divergence (fun e => f e - c e) x = net.divergence f x := by
  have heq : (fun e => f e - c e + c e) = f := by
    funext e
    exact Nat.sub_add_cancel (hle e)
  have h := net.divergence_add (fun e => f e - c e) c x
  rw [heq, hbalance x, add_zero] at h
  exact h.symm

omit [Fintype N] [Fintype E] in
theorem delete_circulation_capacity (c : E → ℕ) (hf : net.InCapacity f) :
    net.InCapacity (fun e => f e - c e) := by
  intro e
  exact (Nat.sub_le _ _).trans (hf e)

include C in
theorem ResidualPotential.delete_circulation_cost
    (hc : ∀ e, 0 < f e → 0 ≤ net.cost e) (c : E → ℕ)
    (hle : ∀ e, c e ≤ f e) (hbalance : ∀ x, net.divergence c x = 0) :
    net.totalCost (fun e => f e - c e) = net.totalCost f := by
  have heq : (fun e => f e - c e + c e) = f := by
    funext e
    exact Nat.sub_add_cancel (hle e)
  have h := net.totalCost_add (fun e => f e - c e) c
  rw [heq, C.supported_circulation_zero_cost net hc c hle hbalance, add_zero] at h
  exact h.symm

assert_no_sorry ResidualPotential.supported_circulation_zero_cost
assert_no_sorry ResidualPotential.delete_circulation_cost
#print axioms ResidualPotential.supported_circulation_zero_cost

end HadwigerConstant.Flows.Network
