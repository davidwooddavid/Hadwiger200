import HadwigerConstant.Paths.RelativeExtraction

/-!
# The exact mixed-system weight

Paper `path:weighted` counts only vertices outside the saved set K.
This file defines that objective on the completed mixed-system interface,
proves existence of an actual minimum, and records the endpoint facts
needed when encoding each directed transition.
-/

set_option autoImplicit false

namespace HadwigerConstant.Paths.RelativeAugmentation

open scoped Classical

universe u
variable {V : Type u} [Fintype V] {G : SimpleGraph V} {W C T : Finset V} {a : ℕ}

namespace MixedSystem

def vertices (P : MixedSystem G W C T a) : Set V := {v | ∃ i, v ∈ (P.path i).vertices}

noncomputable def vertexSet (P : MixedSystem G W C T a) : Finset V :=
  Finset.univ.filter fun v => v ∈ P.vertices

@[simp] theorem mem_vertexSet (P : MixedSystem G W C T a) (v : V) :
    v ∈ P.vertexSet ↔ v ∈ P.vertices := by simp [vertexSet]

noncomputable def weight (P : MixedSystem G W C T a) (K : Finset V) : ℕ := (P.vertexSet \ K).card

def IsMinimumWeight (P : MixedSystem G W C T a) (K : Finset V) : Prop :=
  ∀ P' : MixedSystem G W C T a, P.weight K ≤ P'.weight K

/-- The paper's minimum is obtained by natural-number well ordering, not assumed. -/
theorem exists_minimum_weight (K : Finset V) (h : Nonempty (MixedSystem G W C T a)) :
    ∃ P : MixedSystem G W C T a, P.IsMinimumWeight K := by
  have hex : ∃ n : ℕ, ∃ P : MixedSystem G W C T a, P.weight K = n := by
    obtain ⟨P⟩ := h
    exact ⟨P.weight K, P, rfl⟩
  obtain ⟨P, hP⟩ := Nat.find_spec hex
  refine ⟨P, ?_⟩
  intro P'
  rw [hP]
  exact Nat.find_min' hex ⟨P', rfl⟩

/-- Reindexing changes only source labels, preserving the actual graph paths. -/
noncomputable def toPathSystem (P : MixedSystem G W C T a) :
    PathSystem G ((W ∪ C : Finset V) : Set V) (T : Set V) (Fintype.card (W ⊕ Fin a)) where
  path i := P.path ((Fintype.equivFin (W ⊕ Fin a)).symm i)
  start_mem := by
    intro i
    cases he : (Fintype.equivFin (W ⊕ Fin a)).symm i with
    | inl w => rw [P.start_Z w]; exact Finset.mem_union_left C w.property
    | inr k => exact Finset.mem_union_right W (P.start_C k)
  finish_mem i := P.finish_T _
  disjoint := by
    intro i j hij
    exact P.disjoint (fun h => hij ((Fintype.equivFin (W ⊕ Fin a)).symm.injective h))

theorem toPathSystem_vertexSet (P : MixedSystem G W C T a) :
    MinCost.systemVertices P.toPathSystem = P.vertexSet := by
  ext v
  simp only [MinCost.mem_systemVertices, mem_vertexSet, PathSystem.vertices, vertices]
  constructor
  · rintro ⟨i, hi⟩
    exact ⟨(Fintype.equivFin (W ⊕ Fin a)).symm i, hi⟩
  · rintro ⟨i, hi⟩
    exact ⟨(Fintype.equivFin (W ⊕ Fin a)) i, by simpa [toPathSystem] using hi⟩

omit [Fintype V] in
/-- Every strict successor on a mixed path is outside the prescribed-start sets. -/
theorem successor_not_start_sets (P : MixedSystem G W C T a) (i : W ⊕ Fin a) (n : ℕ)
    (hn : n < (P.path i).length) : (P.path i).walk.getVert (n + 1) ∉ W ∪ C := by
  intro h
  have hm := (P.path i).walk.getVert_mem_support (n + 1)
  have heq : (P.path i).walk.getVert (n + 1) = (P.path i).start := by
    rcases Finset.mem_union.mp h with hW | hC
    · exact P.Z_only_start i _ hm hW
    · exact P.C_only_start i _ hm hC
  have hindex := (P.path i).simple.getVert_injOn
    (show n + 1 ≤ (P.path i).walk.length by exact Nat.succ_le_of_lt hn)
    (show 0 ≤ (P.path i).walk.length by omega)
    (by simpa using heq)
  omega

omit [Fintype V] in
/-- Every nonfinal mixed-path vertex lies outside T. -/
theorem nonfinal_not_target (P : MixedSystem G W C T a) (i : W ⊕ Fin a) (n : ℕ)
    (hn : n < (P.path i).length) : (P.path i).walk.getVert n ∉ T := by
  intro h
  have hm := (P.path i).walk.getVert_mem_support n
  have heq := P.T_only_finish i _ hm h
  have hindex := (P.path i).simple.getVert_injOn
    (show n ≤ (P.path i).walk.length by exact hn.le)
    (show (P.path i).walk.length ≤ (P.path i).walk.length by rfl)
    (by simpa using heq)
  change n < (P.path i).walk.length at hn
  omega

end MixedSystem

/-- The zero/one vertex costs used in the residual augmentation of paper `path:weighted`. -/
noncomputable def outsideWeight (K : Finset V) (v : V) : ℝ := if v ∈ K then 0 else 1

omit [Fintype V] in
theorem outsideWeight_nonneg (K : Finset V) (v : V) : 0 ≤ outsideWeight K v := by
  unfold outsideWeight
  split_ifs <;> norm_num

/-- The natural objective is exactly the real zero/one assignment objective. -/
theorem mixed_weight_eq_sum (P : MixedSystem G W C T a) (K : Finset V) :
    (P.weight K : ℝ) = ∑ v ∈ P.vertexSet, outsideWeight K v := by
  simp [MixedSystem.weight, outsideWeight, Finset.sum_ite, Finset.filter_not]
  congr 1
  ext v
  simp
  tauto

assert_no_sorry MixedSystem.exists_minimum_weight
assert_no_sorry MixedSystem.successor_not_start_sets
assert_no_sorry mixed_weight_eq_sum
#print axioms MixedSystem.exists_minimum_weight

end HadwigerConstant.Paths.RelativeAugmentation
