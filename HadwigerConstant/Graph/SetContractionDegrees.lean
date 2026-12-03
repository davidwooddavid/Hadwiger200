import HadwigerConstant.Graph.SetContraction

/-!
# Original degrees under actual set contraction

Every outside original vertex has no more neighbours after contraction.
The proof injects its new neighbours into its old neighbours. The new
contracted neighbour maps to one actual old neighbour in the contracted
set, and all other neighbours keep their original names.
-/

set_option autoImplicit false
namespace HadwigerConstant.Graph

open scoped Classical
universe u
variable {V : Type u} [Fintype V] {G : SimpleGraph V}

noncomputable def contractSetNeighborLift (A : Finset V) (v : {x : V // x ∉ A})
    (w : (contractSet G A).neighborSet (some v)) : G.neighborSet v.val := by
  rcases w with ⟨w, hw⟩
  cases w with
  | none =>
    have hex : ∃ a ∈ A, G.Adj v.val a := hw
    exact ⟨hex.choose, hex.choose_spec.2⟩
  | some z => exact ⟨z.val, hw⟩

omit [Fintype V] in
lemma contractSetNeighborLift_none_mem (A : Finset V) (v : {x : V // x ∉ A})
    (h : (contractSet G A).Adj (some v) none) :
    (contractSetNeighborLift A v ⟨none, h⟩).val ∈ A := by
  exact (show ∃ a ∈ A, G.Adj v.val a from h).choose_spec.1

omit [Fintype V] in
@[simp] lemma contractSetNeighborLift_some_val (A : Finset V) (v z : {x : V // x ∉ A})
    (h : (contractSet G A).Adj (some v) (some z)) :
    (contractSetNeighborLift A v ⟨some z, h⟩).val = z.val := rfl

omit [Fintype V] in
lemma contractSetNeighborLift_injective (A : Finset V) (v : {x : V // x ∉ A}) :
    Function.Injective (contractSetNeighborLift (G := G) A v) := by
  rintro ⟨x, hx⟩ ⟨y, hy⟩ hxy
  apply Subtype.ext
  cases x with
  | none =>
    cases y with
    | none => rfl
    | some z =>
      have hval := congrArg Subtype.val hxy
      rw [contractSetNeighborLift_some_val] at hval
      have hmem := contractSetNeighborLift_none_mem A v hx
      rw [hval] at hmem
      exact (z.property hmem).elim
  | some z =>
    cases y with
    | none =>
      have hval := congrArg Subtype.val hxy
      rw [contractSetNeighborLift_some_val] at hval
      have hmem := contractSetNeighborLift_none_mem A v hy
      rw [← hval] at hmem
      exact (z.property hmem).elim
    | some w =>
      have hval := congrArg Subtype.val hxy
      simp only [contractSetNeighborLift_some_val] at hval
      exact congrArg Option.some (Subtype.ext hval)

/-- Degrees of all original vertices weakly decrease at a set-contraction step. -/
theorem degree_contractSet_original (A : Finset V) (v : {x : V // x ∉ A}) :
    (contractSet G A).degree (some v) ≤ G.degree v.val := by
  have hc := Fintype.card_le_of_injective (contractSetNeighborLift (G := G) A v)
    (contractSetNeighborLift_injective (G := G) A v)
  simpa only [SimpleGraph.card_neighborSet_eq_degree] using hc

lemma degreeWeight_singleton (v : V) : degreeWeight G {v} = (G.degree v : ℝ) := by
  simp [degreeWeight]

lemma degreeWeight_nonneg (A : Finset V) : 0 ≤ degreeWeight G A := by
  unfold degreeWeight
  exact Finset.sum_nonneg (fun _ _ => Nat.cast_nonneg _)

lemma degreeWeight_univ : degreeWeight G Finset.univ = 2 * (edgeCount G : ℝ) := by
  have h := sum_degrees_eq_twice_edgeCount G
  unfold degreeWeight
  exact_mod_cast h

lemma degreeWeight_le_total (A : Finset V) : degreeWeight G A ≤ 2 * (edgeCount G : ℝ) := by
  rw [← degreeWeight_univ]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => Nat.cast_nonneg _)

end HadwigerConstant.Graph
