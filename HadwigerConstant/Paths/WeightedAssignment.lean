import HadwigerConstant.Paths.WeightedSystems

/-!
# Cost-controlled relative assignment extraction

The relative assignment sources have different permitted start sets.
Every source still has cost zero, and every nonidentity original match
has the cost of its graph vertex. The traced extraction gives the paper's
mixed system with no greater nonnegative vertex cost.
-/

set_option autoImplicit false

namespace HadwigerConstant.Paths.RelativeAugmentation

open MinCost
open scoped Classical

universe u v
variable {V : Type u} [Fintype V] {I : Type v} [Fintype I] {T : Finset V}

/-- Vertex costs with an arbitrary finite source-index type. -/
noncomputable def sourceVertexCost (weight : V → ℝ) : (V ⊕ I) → (V ⊕ ↥T) → ℝ
  | .inl v, .inl w => if v = w then 0 else weight v
  | .inl v, .inr _ => weight v
  | .inr _, _ => 0

noncomputable def activeVertexSet (f : (V ⊕ I) → (V ⊕ ↥T)) : Finset V :=
  Finset.univ.filter fun v => f (.inl v) ≠ .inl v

omit [Fintype I] in
@[simp] theorem mem_activeVertexSet (f : (V ⊕ I) → (V ⊕ ↥T)) (v : V) :
    v ∈ activeVertexSet f ↔ f (.inl v) ≠ .inl v := by simp [activeVertexSet]

/-- The full objective is exactly the original-vertex weight, with all source costs zero. -/
theorem source_assignment_cost {allowed : (V ⊕ I) → (V ⊕ ↥T) → Prop}
    (weight : V → ℝ) (f : Assignment allowed) :
    f.totalCost (sourceVertexCost weight) = ∑ v ∈ activeVertexSet f.map, weight v := by
  simp only [Assignment.totalCost, Fintype.sum_sum_type, sourceVertexCost,
    Finset.sum_const_zero, add_zero]
  rw [activeVertexSet, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro v _
  cases he : f.map (.inl v) with
  | inl w =>
      by_cases hvw : v = w
      · subst w; simp
      · simp [hvw, Ne.symm hvw]
  | inr b => simp

theorem source_assignment_nonnegative {allowed : (V ⊕ I) → (V ⊕ ↥T) → Prop}
    (weight : V → ℝ) (hw : ∀ v, 0 ≤ weight v) (f : Assignment allowed) :
    0 ≤ f.totalCost (sourceVertexCost weight) := by
  rw [source_assignment_cost]
  exact Finset.sum_nonneg (fun v _ => hw v)

variable {G : SimpleGraph V} {W C : Finset V} {a : ℕ}

noncomputable def mixedObjective (weight : V → ℝ) (P : MixedSystem G W C T a) : ℝ :=
  ∑ v ∈ P.vertexSet, weight v

/-- The extraction retains fixed starts, endpoint restrictions and an actual objective bound. -/
theorem exists_mixed_system_cost_le (weight : V → ℝ) (hw : ∀ v, 0 ≤ weight v)
    (f : Assignment (RelativeAssignment.Allowed (transition G C T) (sourceStarts W C a) T)) :
    ∃ P : MixedSystem G W C T a, mixedObjective weight P ≤ f.totalCost (sourceVertexCost weight) := by
  obtain ⟨P, htrace⟩ := mixed_system_of_assignment_traced f
  refine ⟨P, ?_⟩
  have hsub : P.vertexSet ⊆ activeVertexSet f.map := by
    intro v hv
    obtain ⟨i, hi⟩ := (MixedSystem.mem_vertexSet P v).mp hv
    exact (mem_activeVertexSet f.map v).mpr (htrace i v hi)
  rw [source_assignment_cost]
  exact Finset.sum_le_sum_of_subset_of_nonneg hsub (fun v _ _ => hw v)

/-- In particular the exact natural-number weight is bounded by the zero/one assignment cost. -/
theorem exists_mixed_system_weight_le (K : Finset V)
    (f : Assignment (RelativeAssignment.Allowed (transition G C T) (sourceStarts W C a) T)) :
    ∃ P : MixedSystem G W C T a, (P.weight K : ℝ) ≤ f.totalCost (sourceVertexCost (outsideWeight K)) := by
  obtain ⟨P, hP⟩ := exists_mixed_system_cost_le (outsideWeight K) (outsideWeight_nonneg K) f
  exact ⟨P, by simpa [mixedObjective, ← mixed_weight_eq_sum] using hP⟩

assert_no_sorry exists_mixed_system_weight_le
#print axioms exists_mixed_system_weight_le

end HadwigerConstant.Paths.RelativeAugmentation
