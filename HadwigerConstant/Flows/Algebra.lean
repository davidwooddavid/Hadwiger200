import HadwigerConstant.Flows.Optimality

/-!
# Integral-flow algebra and cut conservation

The identities here justify sums of unit path flows and the residual
augmentation's cut counts. They hold for finite labelled networks with
parallel arcs and signed integer supplies.
-/

set_option autoImplicit false

namespace HadwigerConstant.Flows.Network

open scoped Classical

universe u v w
variable {N : Type u} {E : Type v} [Fintype E] (net : Network N E)

@[simp] theorem divergence_zero (x : N) : net.divergence (fun _ => 0) x = 0 := by
  simp [divergence]

theorem divergence_add (f g : E → ℕ) (x : N) :
    net.divergence (fun e => f e + g e) x = net.divergence f x + net.divergence g x := by
  have hite (P : Prop) (a b : ℤ) : (if P then a + b else 0) =
      (if P then a else 0) + (if P then b else 0) := by split_ifs <;> ring
  simp only [divergence, Nat.cast_add, hite, Finset.sum_add_distrib]
  ring

@[simp] theorem totalCost_zero : net.totalCost (fun _ => 0) = 0 := by simp [totalCost]

theorem totalCost_add (f g : E → ℕ) :
    net.totalCost (fun e => f e + g e) = net.totalCost f + net.totalCost g := by
  simp [totalCost, mul_add, Finset.sum_add_distrib]

noncomputable def unitFlow (edge : E) (e : E) : ℕ := if e = edge then 1 else 0

theorem divergence_unitFlow (edge : E) (x : N) :
    net.divergence (unitFlow edge) x =
      (if net.tail edge = x then 1 else 0) - (if net.head edge = x then 1 else 0) := by
  have hsingle (inc : E → Prop) :
      (∑ e, if inc e then (unitFlow edge e : ℤ) else 0) = if inc edge then 1 else 0 := by
    calc
      _ = ∑ e, if e = edge then (if inc e then (1 : ℤ) else 0) else 0 := by
        apply Finset.sum_congr rfl
        intro e _
        by_cases he : e = edge <;> simp [unitFlow, he]
      _ = _ := by simp
  rw [divergence, hsingle (fun e => net.tail e = x), hsingle (fun e => net.head e = x)]

theorem totalCost_unitFlow (edge : E) : net.totalCost (unitFlow edge) = net.cost edge := by
  simp [totalCost, unitFlow, mul_ite]

theorem divergence_finset_sum {J : Type w} (s : Finset J) (flows : J → E → ℕ) (x : N) :
    net.divergence (fun e => ∑ j ∈ s, flows j e) x = ∑ j ∈ s, net.divergence (flows j) x := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert j s hj ih =>
      simp only [Finset.sum_insert hj]
      rw [divergence_add, ih]

theorem totalCost_finset_sum {J : Type w} (s : Finset J) (flows : J → E → ℕ) :
    net.totalCost (fun e => ∑ j ∈ s, flows j e) = ∑ j ∈ s, net.totalCost (flows j) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert j s hj ih =>
      simp only [Finset.sum_insert hj]
      rw [totalCost_add, ih]

/-- Summing vertex supplies over a cut leaves exactly its outgoing minus incoming arc flow. -/
theorem divergence_cut (f : E → ℕ) (S : Finset N) :
    (∑ x ∈ S, net.divergence f x) =
      (∑ e, if net.tail e ∈ S ∧ net.head e ∉ S then (f e : ℤ) else 0) -
        ∑ e, if net.tail e ∉ S ∧ net.head e ∈ S then (f e : ℤ) else 0 := by
  have hcollect (endpoint : E → N) :
      (∑ x ∈ S, ∑ e, if endpoint e = x then (f e : ℤ) else 0) =
        ∑ e, if endpoint e ∈ S then (f e : ℤ) else 0 := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro e _
    simp
  simp only [divergence, Finset.sum_sub_distrib]
  rw [hcollect net.tail, hcollect net.head, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro e _
  by_cases ht : net.tail e ∈ S <;> by_cases hh : net.head e ∈ S <;> simp [ht, hh]

assert_no_sorry divergence_cut
#print axioms divergence_cut

end HadwigerConstant.Flows.Network
