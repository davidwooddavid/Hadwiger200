import HadwigerConstant.SmallGraphs.Allocation

/-! # The actual private vertex sets and their deterministic partition -/

namespace HadwigerConstant.SmallGraphs
open Graph Probability
open scoped BigOperators Classical
noncomputable section
universe u
variable {V : Type u} [DecidableEq V]

/-- The literal private set assigned to copy i inside the fixed host H. -/
def privateSet {q : ℕ} (H : Finset V) (W : Fin q → Finset V) (seeds : Seeds V q)
    (i : Fin q) : Finset V :=
  H.filter (fun v => chooseCopy Finset.univ W v (seeds v) = some i)

theorem chosen_copy_mem {q : ℕ} (C : Finset (Fin q)) (W : Fin q → Finset V)
    (v : V) (seed : AllocationSeed q) (i : Fin q)
    (h : chooseCopy C W v seed = some i) : i ∈ C ∧ v ∈ W i := by
  unfold chooseCopy at h
  split_ifs at h with hnonempty
  · have heq : selectEligible (eligibleCopies C W v) hnonempty seed = i := Option.some.inj h
    have hmem := (selectEligibleSubtype (eligibleCopies C W v) hnonempty seed).property
    change selectEligible (eligibleCopies C W v) hnonempty seed ∈ eligibleCopies C W v at hmem
    rw [heq] at hmem
    exact Finset.mem_filter.mp hmem

theorem privateSet_subset {q : ℕ} (H : Finset V) (W : Fin q → Finset V) (seeds : Seeds V q)
    (i : Fin q) : privateSet H W seeds i ⊆ H ∩ W i := by
  intro v hv
  obtain ⟨hvH, hvChosen⟩ := Finset.mem_filter.mp hv
  exact Finset.mem_inter.mpr ⟨hvH, (chosen_copy_mem Finset.univ W v (seeds v) i hvChosen).2⟩

theorem privateSet_disjoint {q : ℕ} (H : Finset V) (W : Fin q → Finset V) (seeds : Seeds V q) :
    Pairwise fun i j => Disjoint (privateSet H W seeds i) (privateSet H W seeds j) := by
  intro i j hij
  apply Finset.disjoint_left.mpr
  intro v hvi hvj
  have hi := (Finset.mem_filter.mp hvi).2
  have hj := (Finset.mem_filter.mp hvj).2
  exact hij (Option.some.inj (hi.symm.trans hj))

/-- Every host vertex contained in any copy is assigned exactly once. -/
theorem privateSet_cover {q : ℕ} (H : Finset V) (W : Fin q → Finset V) (seeds : Seeds V q) :
    Finset.univ.biUnion (privateSet H W seeds) = H ∩ Finset.univ.biUnion W := by
  ext v
  constructor
  · intro hv
    obtain ⟨i, _, hvi⟩ := Finset.mem_biUnion.mp hv
    obtain ⟨hvH, hvW⟩ := Finset.mem_inter.mp (privateSet_subset H W seeds i hvi)
    exact Finset.mem_inter.mpr ⟨hvH, Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, hvW⟩⟩
  · intro hv
    obtain ⟨hvH, hvW⟩ := Finset.mem_inter.mp hv
    obtain ⟨i, _, hvi⟩ := Finset.mem_biUnion.mp hvW
    have hnonempty : (eligibleCopies Finset.univ W v).Nonempty :=
      ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvi⟩⟩
    let j := selectEligible (eligibleCopies Finset.univ W v) hnonempty (seeds v)
    refine Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _, Finset.mem_filter.mpr ⟨hvH, ?_⟩⟩
    simp only [chooseCopy, dif_pos hnonempty, j]

/-- The allocation functional is exactly the weight of the actual
private set when the ambient weighting is supported inside H. -/
theorem privateSet_weight_eq_allocationWeight [Fintype V] {q : ℕ} (H : Finset V)
    (W : Fin q → Finset V) (seeds : Seeds V q) (i : Fin q) (w : V → ℝ)
    (hw : ∀ v ∉ H, w v = 0) :
    (∑ v ∈ privateSet H W seeds i, w v) = allocationWeight Finset.univ W i w seeds := by
  rw [privateSet, Finset.sum_filter]
  unfold allocationWeight allocationContribution
  apply Finset.sum_subset (Finset.subset_univ H)
  intro v _ hvH
  rw [hw v hvH]
  split_ifs <;> rfl

end
end HadwigerConstant.SmallGraphs
