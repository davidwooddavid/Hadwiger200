import Mathlib

/-!
# Finite integral flows and the residual-potential optimality certificate

The paper uses minimum-cost flows with integral capacities. This file
proves the relevant weak-duality statement directly from finite sums.
No max-flow, min-cost-flow or linear-programming theorem is assumed.
-/

set_option autoImplicit false

namespace HadwigerConstant.Flows

open scoped Classical

universe u v

structure Network (N : Type u) (E : Type v) where
  tail : E → N
  head : E → N
  capacity : E → ℕ
  cost : E → ℝ

namespace Network

variable {N : Type u} {E : Type v} [Fintype N] [Fintype E] (net : Network N E)

/-- Integral supply is outgoing flow minus incoming flow, with unrestricted signed demands. -/
noncomputable def divergence (f : E → ℕ) (x : N) : ℤ :=
  (∑ e, if net.tail e = x then (f e : ℤ) else 0) -
    ∑ e, if net.head e = x then (f e : ℤ) else 0

def InCapacity (f : E → ℕ) : Prop := ∀ e, f e ≤ net.capacity e

def HasBalance (f : E → ℕ) (supply : N → ℤ) : Prop :=
  ∀ x, net.divergence f x = supply x

noncomputable def totalCost (f : E → ℕ) : ℝ := ∑ e, net.cost e * (f e : ℝ)

/-- A residual reverse arc has the negated original cost. -/
structure ResidualPotential (f : E → ℕ) where
  potential : N → ℝ
  forward : ∀ e, f e < net.capacity e → potential (net.head e) ≤ potential (net.tail e) + net.cost e
  reverse : ∀ e, 0 < f e → potential (net.tail e) ≤ potential (net.head e) - net.cost e

/-- The finite flow/potential identity used in minimum-cost weak duality. -/
theorem potential_telescope (f : E → ℕ) (p : N → ℝ) :
    ∑ e, (p (net.tail e) - p (net.head e)) * (f e : ℝ) =
      ∑ x, p x * (net.divergence f x : ℝ) := by
  have hout : (∑ x, p x * ∑ e, if net.tail e = x then (f e : ℝ) else 0) =
      ∑ e, p (net.tail e) * (f e : ℝ) := by
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro e _
    simp [mul_ite]
  have hin : (∑ x, p x * ∑ e, if net.head e = x then (f e : ℝ) else 0) =
      ∑ e, p (net.head e) * (f e : ℝ) := by
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro e _
    simp [mul_ite]
  simp only [divergence, Int.cast_sub, Int.cast_sum, Int.cast_ite, Int.cast_natCast,
    Int.cast_zero, mul_sub, Finset.sum_sub_distrib]
  rw [hout, hin]
  simp only [sub_mul, Finset.sum_sub_distrib]

theorem potential_difference_zero (f g : E → ℕ) (p : N → ℝ)
    (hbalance : ∀ x, net.divergence f x = net.divergence g x) :
    ∑ e, (p (net.tail e) - p (net.head e)) * ((g e : ℝ) - f e) = 0 := by
  simp only [mul_sub, Finset.sum_sub_distrib]
  rw [potential_telescope, potential_telescope]
  have heq : (∑ x, p x * (net.divergence g x : ℝ)) =
      ∑ x, p x * (net.divergence f x : ℝ) := by
    apply Finset.sum_congr rfl
    intro x _
    rw [hbalance x]
  rw [heq, sub_self]

/-- A proved residual certificate establishes global minimum cost among all integral competitors. -/
theorem ResidualPotential.minimum {f : E → ℕ} (C : net.ResidualPotential f)
    (g : E → ℕ) (hg : net.InCapacity g)
    (hbalance : ∀ x, net.divergence f x = net.divergence g x) :
    net.totalCost f ≤ net.totalCost g := by
  let p := C.potential
  have hpoint (e : E) :
      0 ≤ (net.cost e + p (net.tail e) - p (net.head e)) * ((g e : ℝ) - f e) := by
    rcases lt_trichotomy (f e) (g e) with hfg | heq | hgf
    · have hforward := C.forward e (lt_of_lt_of_le hfg (hg e))
      apply mul_nonneg
      · dsimp [p]
        linarith
      · exact sub_nonneg.mpr (by exact_mod_cast hfg.le)
    · rw [heq]
      simp
    · have hreverse := C.reverse e (lt_of_le_of_lt (Nat.zero_le _) hgf)
      apply mul_nonneg_of_nonpos_of_nonpos
      · dsimp [p]
        linarith
      · exact_mod_cast (show (g e : ℤ) - f e ≤ 0 by exact sub_nonpos.mpr (by exact_mod_cast hgf.le))
  have hzero := net.potential_difference_zero f g p hbalance
  have hsplit : (∑ e, (net.cost e + p (net.tail e) - p (net.head e)) * ((g e : ℝ) - f e)) =
      (∑ e, net.cost e * ((g e : ℝ) - f e)) +
        ∑ e, (p (net.tail e) - p (net.head e)) * ((g e : ℝ) - f e) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro e _
    ring
  have hcost : 0 ≤ net.totalCost g - net.totalCost f := by
    have hsum := Finset.sum_nonneg (s := Finset.univ) (fun e _ => hpoint e)
    rw [hsplit, hzero, add_zero] at hsum
    simpa [totalCost, mul_sub, Finset.sum_sub_distrib] using hsum
  exact sub_nonneg.mp hcost

assert_no_sorry ResidualPotential.minimum
#print axioms ResidualPotential.minimum

end Network
end HadwigerConstant.Flows
