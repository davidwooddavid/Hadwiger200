import HadwigerConstant.Flows.ResidualDifference

/-!
# Potential-level cut counts for a minimum residual augmentation

These are conservation consequences of an actual integral flow and its
residual certificate. No interval-overlap hypothesis is assumed. With
nonnegative costs on used arcs, used arcs never decrease the potential.
Consequently, at most `a` positive-flow arcs cross a strict potential
level in a flow with supply `a` at one source and demand `a` at one sink.
-/

set_option autoImplicit false

namespace HadwigerConstant.Flows.Network

open scoped Classical

universe u v
variable {N : Type u} {E : Type v} [Fintype N] [Fintype E]
variable (net : Network N E) {f : E → ℕ} (C : net.ResidualPotential f)

omit [Fintype N] [Fintype E] in
theorem ResidualPotential.used_potential_mono
    (hc : ∀ e, 0 < f e → 0 ≤ net.cost e) (e : E) (he : 0 < f e) :
    C.potential (net.tail e) ≤ C.potential (net.head e) := by
  have hr := C.reverse e he
  have hn := hc e he
  linarith

noncomputable def ResidualPotential.below (r : ℝ) : Finset N :=
  Finset.univ.filter (fun x => C.potential x < r)

noncomputable def ResidualPotential.crossing (r : ℝ) : Finset E :=
  Finset.univ.filter (fun e => C.potential (net.tail e) < r ∧
    r ≤ C.potential (net.head e) ∧ 0 < f e)

theorem ResidualPotential.incoming_zero
    (hc : ∀ e, 0 < f e → 0 ≤ net.cost e) (r : ℝ) :
    (∑ e, if net.tail e ∉ C.below net r ∧ net.head e ∈ C.below net r
      then (f e : ℤ) else 0) = 0 := by
  apply Finset.sum_eq_zero
  intro e _
  split_ifs with he
  · have ht : r ≤ C.potential (net.tail e) := by
      simpa [ResidualPotential.below, not_lt] using he.1
    have hh : C.potential (net.head e) < r := by
      simpa [ResidualPotential.below] using he.2
    have hf : f e = 0 := by
      by_contra hf
      have hm := C.used_potential_mono net hc e (Nat.pos_of_ne_zero hf)
      linarith
    simp [hf]
  · rfl

theorem ResidualPotential.crossing_card_le_supply
    (hc : ∀ e, 0 < f e → 0 ≤ net.cost e) (source sink : N) (a : ℕ)
    (hb : ∀ x, net.divergence f x =
      (if x = source then (a : ℤ) else 0) - (if x = sink then a else 0))
    (r : ℝ) : (C.crossing net r).card ≤ a := by
  have hcut := net.divergence_cut f (C.below net r)
  rw [C.incoming_zero net hc r, sub_zero] at hcut
  have hs : (∑ x ∈ C.below net r, net.divergence f x) =
      (if source ∈ C.below net r then (a : ℤ) else 0) -
        (if sink ∈ C.below net r then a else 0) := by
    simp_rw [hb]
    rw [Finset.sum_sub_distrib]
    simp
  have hout : (∑ e, if net.tail e ∈ C.below net r ∧ net.head e ∉ C.below net r
      then (f e : ℤ) else 0) ≤ (a : ℤ) := by
    rw [← hcut, hs]
    split_ifs <;> omega
  have hcount : ((C.crossing net r).card : ℤ) ≤
      ∑ e, if net.tail e ∈ C.below net r ∧ net.head e ∉ C.below net r
      then (f e : ℤ) else 0 := by
    have hcard : ((C.crossing net r).card : ℤ) =
        ∑ e, if e ∈ C.crossing net r then (1 : ℤ) else 0 := by simp
    rw [hcard]
    apply Finset.sum_le_sum
    intro e _
    by_cases he : e ∈ C.crossing net r
    · have hm := (Finset.mem_filter.mp he).2
      have ht : net.tail e ∈ C.below net r := by simp [ResidualPotential.below, hm.1]
      have hh : net.head e ∉ C.below net r := by
        simp [ResidualPotential.below, not_lt.mpr hm.2.1]
      simp only [he, ↓reduceIte, ht, hh]
      exact_mod_cast hm.2.2
    · simp only [he, ↓reduceIte]
      split_ifs <;> positivity
  exact_mod_cast hcount.trans hout

theorem ResidualPotential.crossing_eq_empty_below_source
    (hc : ∀ e, 0 < f e → 0 ≤ net.cost e) (source sink : N) (a : ℕ)
    (hb : ∀ x, net.divergence f x =
      (if x = source then (a : ℤ) else 0) - (if x = sink then a else 0))
    (r : ℝ) (hr : r ≤ C.potential source) : C.crossing net r = ∅ := by
  have hcut := net.divergence_cut f (C.below net r)
  rw [C.incoming_zero net hc r, sub_zero] at hcut
  have hs : source ∉ C.below net r := by
    simp [ResidualPotential.below, not_lt.mpr hr]
  have hout : (∑ e, if net.tail e ∈ C.below net r ∧ net.head e ∉ C.below net r
      then (f e : ℤ) else 0) ≤ 0 := by
    rw [← hcut]
    simp_rw [hb]
    rw [Finset.sum_sub_distrib]
    simp only [Finset.sum_ite_eq', hs, ↓reduceIte, zero_sub]
    exact neg_nonpos.mpr (Finset.sum_nonneg (fun _ _ => Nat.cast_nonneg _))
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro e he
  have hm := (Finset.mem_filter.mp he).2
  have ht : net.tail e ∈ C.below net r := by simp [ResidualPotential.below, hm.1]
  have hh : net.head e ∉ C.below net r := by
    simp [ResidualPotential.below, not_lt.mpr hm.2.1]
  have hepos : 0 < (if net.tail e ∈ C.below net r ∧ net.head e ∉ C.below net r
      then (f e : ℤ) else 0) := by simp [ht, hh]; exact_mod_cast hm.2.2
  have hle := Finset.single_le_sum
    (f := fun e => if net.tail e ∈ C.below net r ∧ net.head e ∉ C.below net r
      then (f e : ℤ) else 0)
    (fun e _ => by split_ifs <;> positivity) (Finset.mem_univ e)
  linarith

assert_no_sorry ResidualPotential.crossing_card_le_supply
assert_no_sorry ResidualPotential.crossing_eq_empty_below_source
#print axioms ResidualPotential.crossing_card_le_supply

end HadwigerConstant.Flows.Network
