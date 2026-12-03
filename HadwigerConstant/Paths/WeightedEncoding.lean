import HadwigerConstant.Paths.WeightedAssignment
import HadwigerConstant.Paths.MinCostResidual

/-!
# The exact mixed-system/assignment objective correspondence

The given mixed system is encoded with its actual fixed W starts and
free C starts. Every directed original transition retains the no-entry-C
and no-exit-T restrictions. Its objective is preserved for every vertex
weight. Thus a minimum-weight mixed system is itself a minimum-cost
assignment, without an assumed optimisation theorem.
-/

set_option autoImplicit false

namespace HadwigerConstant.Paths.RelativeAugmentation.WeightedEncoding

open MinCost
open scoped Classical

universe u
variable {V : Type u} [Fintype V] {G : SimpleGraph V} {W C T : Finset V} {a : ℕ}

noncomputable def encodedMap (P : MixedSystem G W C T a) :
    (V ⊕ (W ⊕ Fin a)) → (V ⊕ ↥T) :=
  (PathEncoding.assignment P.toPathSystem).map ∘
    (Equiv.sumCongr (Equiv.refl V) (Fintype.equivFin (W ⊕ Fin a)))

@[simp] theorem encoded_original (P : MixedSystem G W C T a) (v : V) :
    encodedMap P (.inl v) = (PathEncoding.assignment P.toPathSystem).map (.inl v) := rfl

theorem encoded_source (P : MixedSystem G W C T a) (i : W ⊕ Fin a) :
    encodedMap P (.inr i) = .inl (P.path i).start := by
  simpa [encodedMap, MixedSystem.toPathSystem] using
    PathEncoding.assignment_start P.toPathSystem ((Fintype.equivFin (W ⊕ Fin a)) i)

theorem encoded_allowed (P : MixedSystem G W C T a) (x : V ⊕ (W ⊕ Fin a)) :
    RelativeAssignment.Allowed (transition G C T) (sourceStarts W C a) T x (encodedMap P x) := by
  cases x with
  | inl v =>
      rw [encoded_original]
      let Q := P.toPathSystem
      by_cases hv : v ∈ Q.vertices
      · obtain ⟨j, hj⟩ := hv
        obtain ⟨n, hn, hnle⟩ := (Q.path j).walk.mem_support_iff_exists_getVert.mp hj
        by_cases hnlt : n < (Q.path j).length
        · have he := PathEncoding.assignment_successor Q j n hnlt
          rw [hn] at he
          change RelativeAssignment.Allowed (transition G C T) (sourceStarts W C a) T (.inl v)
            ((PathEncoding.assignment Q).map (.inl v))
          rw [he]
          apply Or.inr
          have hadj := (Q.path j).walk.adj_getVert_succ hnlt
          have htail := P.nonfinal_not_target ((Fintype.equivFin (W ⊕ Fin a)).symm j) n hnlt
          have hhead := P.successor_not_start_sets ((Fintype.equivFin (W ⊕ Fin a)).symm j) n hnlt
          change (Q.path j).walk.getVert n ∉ T at htail
          exact ⟨by simpa [hn] using hadj, by simpa [hn] using htail,
            fun hC => hhead (Finset.mem_union_right W hC)⟩
        · have hlen : n = (Q.path j).walk.length := by
            change n ≤ (Q.path j).walk.length at hnle
            change ¬ n < (Q.path j).walk.length at hnlt
            omega
          have hvlast : v = (Q.path j).finish := by
            rw [hlen, SimpleGraph.Walk.getVert_length] at hn
            exact hn.symm
          change RelativeAssignment.Allowed (transition G C T) (sourceStarts W C a) T (.inl v)
            ((PathEncoding.assignment Q).map (.inl v))
          rw [hvlast, SplitResidual.assignment_finish Q j]
          rfl
      · have he := (PathEncoding.assignment_fixed_iff Q v).mpr hv
        change RelativeAssignment.Allowed (transition G C T) (sourceStarts W C a) T (.inl v)
          ((PathEncoding.assignment Q).map (.inl v))
        rw [he]
        exact Or.inl rfl
  | inr i =>
      rw [encoded_source]
      cases i with
      | inl w => simp [RelativeAssignment.Allowed, sourceStarts, P.start_Z w]
      | inr k => exact P.start_C k

noncomputable def assignment (P : MixedSystem G W C T a) :
    Assignment (RelativeAssignment.Allowed (transition G C T) (sourceStarts W C a) T) where
  map := encodedMap P
  injective := (PathEncoding.assignment P.toPathSystem).injective.comp
    (Equiv.sumCongr (Equiv.refl V) (Fintype.equivFin (W ⊕ Fin a))).injective
  admissible := encoded_allowed P

theorem active_eq (P : MixedSystem G W C T a) :
    activeVertexSet (assignment P).map = P.vertexSet := by
  have heq : activeVertexSet (assignment P).map =
      MinCost.activeVertices (PathEncoding.assignment P.toPathSystem).map := by
    ext v
    simp [activeVertexSet, MinCost.activeVertices, assignment, encoded_original]
  rw [heq, PathEncoding.active_eq_systemVertices, P.toPathSystem_vertexSet]

/-- The full objective, including all used C starts, is preserved exactly. -/
theorem assignment_cost (weight : V → ℝ) (P : MixedSystem G W C T a) :
    (assignment P).totalCost (sourceVertexCost weight) = mixedObjective weight P := by
  rw [source_assignment_cost, active_eq]
  rfl

theorem assignment_weight_cost (K : Finset V) (P : MixedSystem G W C T a) :
    (assignment P).totalCost (sourceVertexCost (outsideWeight K)) = (P.weight K : ℝ) := by
  rw [assignment_cost]
  exact (mixed_weight_eq_sum P K).symm

/-- Actual minimum mixed weight gives actual assignment optimality. -/
theorem minimum_assignment (K : Finset V) (P : MixedSystem G W C T a) (hP : P.IsMinimumWeight K) :
    (assignment P).IsMinimum (sourceVertexCost (outsideWeight K)) := by
  intro f
  obtain ⟨P', hbound⟩ := exists_mixed_system_weight_le K f
  have hweight : (P.weight K : ℝ) ≤ P'.weight K := by exact_mod_cast hP P'
  rw [assignment_weight_cost]
  exact hweight.trans hbound

/-- The weighted residual-potential input is proved from the paper's mixed-system objective. -/
theorem minimum_weight_has_potentials (K : Finset V) (P : MixedSystem G W C T a)
    (hP : P.IsMinimumWeight K) :
    ∃ pL : (V ⊕ (W ⊕ Fin a)) → ℝ, ∃ pR : (V ⊕ ↥T) → ℝ,
      (∀ x y, RelativeAssignment.Allowed (transition G C T) (sourceStarts W C a) T x y →
        pR y ≤ pL x + sourceVertexCost (outsideWeight K) x y) ∧
      ∀ x, pR ((assignment P).map x) = pL x +
        sourceVertexCost (outsideWeight K) x ((assignment P).map x) :=
  Assignment.minimum_has_bipartite_potentials _ _ (minimum_assignment K P hP)

assert_no_sorry assignment_cost
assert_no_sorry minimum_assignment
#print axioms minimum_assignment

end HadwigerConstant.Paths.RelativeAugmentation.WeightedEncoding
