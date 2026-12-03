import HadwigerConstant.Flows.Algebra

/-!
# Signed differences as literal residual augmentations

Positive differences use original forward residual arcs and negative
differences use reverse residual arcs. Common flow is cancelled. The
construction respects capacities, subtracts supplies and costs exactly,
and inherits the final flow's residual-potential certificate.
-/

set_option autoImplicit false

namespace HadwigerConstant.Flows.Network

open scoped Classical

universe u v
variable {N : Type u} {E : Type v} [Fintype E] (net : Network N E)

/-- `true` denotes an original forward arc and `false` its residual reverse. -/
def residual (base : E → ℕ) : Network N (E × Bool) where
  tail e := if e.2 then net.tail e.1 else net.head e.1
  head e := if e.2 then net.head e.1 else net.tail e.1
  capacity e := if e.2 then net.capacity e.1 - base e.1 else base e.1
  cost e := if e.2 then net.cost e.1 else -net.cost e.1

def difference (_net : Network N E) (base f : E → ℕ) (e : E × Bool) : ℕ :=
  if e.2 then f e.1 - base e.1 else base e.1 - f e.1

omit [Fintype E] in
/-- Canonical cancellation returns the actual final integral arc flow. -/
theorem difference_cancellation (base f : E → ℕ) (e : E) :
    base e + net.difference base f (e, true) - net.difference base f (e, false) = f e := by
  simp only [difference, Bool.false_eq_true, ↓reduceIte]
  omega

omit [Fintype E] in
theorem difference_signed (base f : E → ℕ) (e : E) :
    (net.difference base f (e, true) : ℤ) - net.difference base f (e, false) = (f e : ℤ) - base e := by
  simp only [difference, Bool.false_eq_true, ↓reduceIte]
  omega

omit [Fintype E] in
theorem difference_capacity (base f : E → ℕ) (_hb : net.InCapacity base) (hf : net.InCapacity f) :
    (net.residual base).InCapacity (net.difference base f) := by
  intro e
  obtain ⟨e, direction⟩ := e
  cases direction <;> simp only [difference, residual, Bool.false_eq_true, ↓reduceIte]
  · exact Nat.sub_le _ _
  · exact Nat.sub_le_sub_right (hf e) (base e)

/-- Incidence form makes the change-of-supply calculation independent of parallel arcs. -/
theorem divergence_incidence (f : E → ℕ) (x : N) :
    net.divergence f x = ∑ e,
      ((if net.tail e = x then (1 : ℤ) else 0) - (if net.head e = x then 1 else 0)) * (f e : ℤ) := by
  rw [divergence, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro e _
  by_cases ht : net.tail e = x <;> by_cases hh : net.head e = x <;> simp [ht, hh]

/-- Every intermediate fixed supply cancels, leaving precisely final minus initial balance. -/
theorem difference_divergence (base f : E → ℕ) (x : N) :
    (net.residual base).divergence (net.difference base f) x =
      net.divergence f x - net.divergence base x := by
  rw [divergence_incidence, divergence_incidence, divergence_incidence]
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_bool, residual, Bool.false_eq_true, ↓reduceIte]
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro e _
  have hs := net.difference_signed base f e
  by_cases ht : net.tail e = x <;> by_cases hh : net.head e = x <;> simp [ht, hh] at ⊢ <;>
    linarith

/-- The residual augmentation has exactly final cost minus initial cost. -/
theorem difference_cost (base f : E → ℕ) :
    (net.residual base).totalCost (net.difference base f) = net.totalCost f - net.totalCost base := by
  unfold totalCost
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_bool, residual, Bool.false_eq_true, ↓reduceIte]
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro e _
  have hs : (net.difference base f (e, true) : ℝ) - net.difference base f (e, false) =
      (f e : ℝ) - base e := by exact_mod_cast net.difference_signed base f e
  linear_combination net.cost e * hs

variable [Fintype N]

/-- A final-flow certificate supplies the paper's residual-of-augmentation certificate. -/
noncomputable def ResidualPotential.difference {f : E → ℕ} (C : net.ResidualPotential f)
    (base : E → ℕ) (hb : net.InCapacity base) (_hf : net.InCapacity f) :
    (net.residual base).ResidualPotential (net.difference base f) := by
  refine ⟨C.potential, ?_, ?_⟩
  · rintro ⟨e, direction⟩ hremaining
    cases direction
    · have hfpos : 0 < f e := by
        simp only [Network.difference, residual, Bool.false_eq_true, ↓reduceIte] at hremaining
        omega
      have h := C.reverse e hfpos
      simpa [residual, sub_eq_add_neg] using h
    · have hfsmall : f e < net.capacity e := by
        simp only [Network.difference, residual, ↓reduceIte] at hremaining
        have hbase := hb e
        omega
      simpa [residual] using C.forward e hfsmall
  · rintro ⟨e, direction⟩ hpositive
    cases direction
    · have hfsmall : f e < net.capacity e := by
        simp only [Network.difference, Bool.false_eq_true, ↓reduceIte] at hpositive
        have hbase := hb e
        omega
      have h := C.forward e hfsmall
      simpa [residual, sub_neg_eq_add] using h
    · have hfpos : 0 < f e := by
        simp only [Network.difference, ↓reduceIte] at hpositive
        omega
      simpa [residual] using C.reverse e hfpos

/-- The canonical signed augmentation is genuinely minimum among all feasible residual competitors. -/
theorem difference_minimum {f : E → ℕ} (C : net.ResidualPotential f)
    (base : E → ℕ) (hb : net.InCapacity base) (hf : net.InCapacity f)
    (h : (E × Bool) → ℕ) (hh : (net.residual base).InCapacity h)
    (hbalance : ∀ x, (net.residual base).divergence (net.difference base f) x =
      (net.residual base).divergence h x) :
    (net.residual base).totalCost (net.difference base f) ≤ (net.residual base).totalCost h :=
  (C.difference net base hb hf).minimum _ h hh hbalance

assert_no_sorry difference_divergence
assert_no_sorry difference_cost
assert_no_sorry difference_minimum
#print axioms difference_minimum

end HadwigerConstant.Flows.Network
