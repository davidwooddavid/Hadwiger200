import HadwigerConstant.Paths.MinCostAssignment
import HadwigerConstant.Paths.MengerExtraction

/-!
# Vertex costs and the Hall path encoding

The assignment objective counts each used original vertex once. Identity
matches represent unused vertices and cost zero. This file keeps vertex
weights general and nonnegative, including the paper's constant-one and
saved-set zero/one cases. It records the exact path objective and proves
the cost-controlled extraction direction.
-/

set_option autoImplicit false

namespace HadwigerConstant.Paths.MinCost

open scoped Classical

open Menger
open Menger.Extraction

universe u v
variable {V : Type u} {W : Type v} {q : ℕ}

/-- A source orbit cannot enter an identity match, by backward cancellation. -/
theorem reachable_not_self {f : (V ⊕ Fin q) → (V ⊕ W)}
    (hf : Function.Injective f) {i : Fin q} {x : V ⊕ Fin q}
    (hx : Reach f (.inr i) x) : ¬ Step f x x := by
  induction hx with
  | refl => exact False.elim
  | @tail y x hy hedge ih =>
      intro hself
      have heq := predecessor_unique hf hedge hself
      subst x
      exact ih hedge

variable [Fintype V] {G : SimpleGraph V} {A B : Finset V}

/-- Charge a used original vertex on its outgoing nonidentity or sink match. -/
noncomputable def vertexCost (weight : V → ℝ) : (V ⊕ Fin q) → (V ⊕ ↥B) → ℝ
  | .inl v, .inl w => if v = w then 0 else weight v
  | .inl v, .inr _ => weight v
  | .inr _, _ => 0

noncomputable def activeVertices (f : (V ⊕ Fin q) → (V ⊕ ↥B)) : Finset V := by
  classical
  exact Finset.univ.filter fun v => f (.inl v) ≠ .inl v

@[simp] theorem mem_activeVertices (f : (V ⊕ Fin q) → (V ⊕ ↥B)) (v : V) :
    v ∈ activeVertices f ↔ f (.inl v) ≠ .inl v := by
  classical
  simp [activeVertices]

/-- The assignment cost is precisely the sum of weights on nonidentity original matches. -/
theorem assignment_cost_eq_active (weight : V → ℝ)
    (f : Assignment (Hall.Allowed G A B q)) :
    f.totalCost (vertexCost weight) = ∑ v ∈ activeVertices f.map, weight v := by
  classical
  simp only [Assignment.totalCost, Fintype.sum_sum_type, vertexCost,
    Finset.sum_const_zero, add_zero]
  rw [activeVertices, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro v _
  cases he : f.map (.inl v) with
  | inl w =>
      by_cases hvw : v = w
      · subst w
        simp
      · simp [hvw, Ne.symm hvw]
  | inr b => simp

/-- The vertices used by a path system as a finite set, including every endpoint. -/
noncomputable def systemVertices {A B : Set V} (Q : PathSystem G A B q) : Finset V := by
  classical
  exact Finset.univ.filter fun v => v ∈ Q.vertices

@[simp] theorem mem_systemVertices {A B : Set V} (Q : PathSystem G A B q) (v : V) :
    v ∈ systemVertices Q ↔ v ∈ Q.vertices := by
  classical
  simp [systemVertices]

noncomputable def systemWeight {A B : Set V} (weight : V → ℝ) (Q : PathSystem G A B q) : ℝ :=
  ∑ v ∈ systemVertices Q, weight v

/-- Vertex-disjointness gives the exact length-plus-number-of-paths objective. -/
theorem systemVertices_card {A B : Set V} (Q : PathSystem G A B q) :
    (systemVertices Q).card = Q.length + q := by
  classical
  have heq : systemVertices Q = Finset.univ.biUnion fun i => (Q.path i).walk.support.toFinset := by
    ext v
    simp [systemVertices, PathSystem.vertices, GraphPath.vertices]
  have hdisjoint : ((Finset.univ : Finset (Fin q)) : Set (Fin q)).PairwiseDisjoint
      (fun i => (Q.path i).walk.support.toFinset) := by
    intro i _ k _ hik
    apply Finset.disjoint_left.mpr
    intro v hvi hvk
    exact Set.disjoint_left.mp (Q.disjoint hik) (List.mem_toFinset.mp hvi) (List.mem_toFinset.mp hvk)
  calc
    (systemVertices Q).card = ∑ i, (Q.path i).walk.support.toFinset.card := by
      rw [heq, Finset.card_biUnion hdisjoint]
    _ = ∑ i, ((Q.path i).length + 1) := by
      apply Finset.sum_congr rfl
      intro i _
      rw [List.toFinset_card_of_nodup (Q.path i).simple.support_nodup]
      simp [GraphPath.length]
    _ = Q.length + q := by simp [PathSystem.length, Finset.sum_add_distrib]

theorem systemWeight_one {A B : Set V} (Q : PathSystem G A B q) :
    systemWeight (fun _ => (1 : ℝ)) Q = (Q.length : ℝ) + q := by
  simp [systemWeight, systemVertices_card]

/-- Cost-controlled extraction. No cycle-free assumption is needed for the unused assignment part. -/
theorem exists_system_of_assignment (weight : V → ℝ) (hw : ∀ v, 0 ≤ weight v)
    (f : Assignment (Hall.Allowed G A B q)) :
    ∃ Q : PathSystem G (A : Set V) (B : Set V) q,
      systemWeight weight Q ≤ f.totalCost (vertexCost weight) := by
  classical
  choose path hstart hfinish horbit using exists_path_in_orbit f.injective f.admissible
  let Q : PathSystem G (A : Set V) (B : Set V) q :=
    ⟨path, hstart, hfinish, fun i k hik => Set.disjoint_left.mpr (fun z hzi hzk =>
      hik (sources_eq_of_reachable f.injective (horbit i z hzi) (horbit k z hzk)))⟩
  refine ⟨Q, ?_⟩
  have hsub : systemVertices Q ⊆ activeVertices f.map := by
    intro v hv
    obtain ⟨i, hi⟩ := (mem_systemVertices Q v).mp hv
    exact (mem_activeVertices f.map v).mpr (reachable_not_self f.injective (horbit i v hi))
  rw [assignment_cost_eq_active]
  exact Finset.sum_le_sum_of_subset_of_nonneg hsub (fun v _ _ => hw v)

/-- The reverse objective comparison needed for the paper's unit-cost flow argument. -/
theorem exists_system_length_le_assignment
    (f : Assignment (Hall.Allowed G A B q)) :
    ∃ Q : PathSystem G (A : Set V) (B : Set V) q,
      (Q.length : ℝ) + q ≤ f.totalCost (vertexCost (fun _ => (1 : ℝ))) := by
  obtain ⟨Q, hQ⟩ := exists_system_of_assignment (fun _ => (1 : ℝ)) (by norm_num) f
  exact ⟨Q, by simpa only [systemWeight_one] using hQ⟩

assert_no_sorry assignment_cost_eq_active
assert_no_sorry exists_system_of_assignment
#print axioms exists_system_of_assignment

end HadwigerConstant.Paths.MinCost
