import HadwigerConstant.Paths.WeightedResult

/-!
# The deleted set for a specified saved minimum mixed system

Histories retain the actual chosen minimum system. The same residual
certificate proof of6.6 supplies E and all three properties for that
specified minimum, without changing any path or assuming a new flow
certificate. This is the given-minimum form of the checked6.6 argument.
-/

set_option autoImplicit false
namespace HadwigerConstant.History
open Graph Paths Paths.RelativeAugmentation Paths.RelativeAugmentation.WeightedSplit
open scoped Classical
universe u
variable {V : Type u} [Fintype V] {G : SimpleGraph V} {W C T : Finset V}

/-- Paper `path:weighted` (Lemma 6.6), with a = |W| and the exact saved set K. -/
theorem weighted_witness_for_minimum
    (Q : PathSystem G (W : Set V) (T : Set V) W.card)
    (hQ : Menger.IsABSystem Q) (havoid : ∀ v ∈ Q.vertices, v ∉ C)
    (hCT : Disjoint C T) (ha : 1 ≤ W.card)
    (P : MixedSystem G W C T W.card)
    (hP : P.IsMinimumWeight (T ∪ MinCost.systemVertices Q)) :
    let K := T ∪ MinCost.systemVertices Q
    ∃ E : Finset V,
      (∀ v ∈ E, v ∈ P.vertices ∧ v ∉ K ∧ v ∉ C) ∧ E.card ≤ W.card ∧
      (∀ v ∈ C, v ∉ P.vertices → ∀ u ∈ P.vertices,
        u ∉ K → u ∉ C → u ∉ E → ¬ G.Adj v u) ∧
      (∀ v, v ∉ K → v ∉ C → v ∉ P.vertices → ∀ i : W ⊕ Fin W.card,
        (((P.path i).neighborsOn v) \ K).card ≤ 3) ∧
      (∀ S : Set V, (∀ v ∈ S, v ∈ P.vertices ∧ v ∉ K ∧ v ∉ C) →
        (edgeCount (G.induce S) : ℝ) ≤
          ((3 * (W.card : ℝ) - 1) / 2) * Fintype.card S) := by
  let K := T ∪ MinCost.systemVertices Q
  have hTK : T ⊆ K := Finset.subset_union_left
  have hCK : Disjoint C K := by
    apply Finset.disjoint_left.mpr
    intro v hvC hvK
    rcases Finset.mem_union.mp hvK with hvT | hvQ
    · exact Finset.disjoint_left.mp hCT hvC hvT
    · exact havoid v ((MinCost.mem_systemVertices Q v).mp hvQ) hvC
  obtain ⟨P₀, hP₀⟩ := exists_zero_system Q hQ havoid
  have hK : P₀.vertices ⊆ (K : Set V) := by
    intro v hv
    rw [hP₀] at hv
    exact Finset.mem_union_right T ((MinCost.mem_systemVertices Q v).mpr hv)
  have hWK : W ⊆ K := by
    intro v hv
    let w : W := ⟨v, hv⟩
    apply hK
    refine ⟨.inl w, ?_⟩
    change w.val ∈ (P₀.path (.inl w)).vertices
    rw [← P₀.start_Z w]
    exact (P₀.path (.inl w)).start_mem
  obtain ⟨C₀⟩ := minimum_has_certificate K P hP ha
  refine ⟨C₀.deleted, C₀.deleted_subset, C₀.deleted_card P₀ hK hCK, ?_, ?_, ?_⟩
  · exact C₀.unused_C_no_neighbor hTK hCK
  · intro v hvK hvC hvP i
    exact hP.positive_neighborsOn_le_three P K hWK hTK v hvP hvK hvC i
  · exact C₀.new_vertices_density P₀ hK hTK ha


assert_no_sorry weighted_witness_for_minimum
#print axioms weighted_witness_for_minimum
end HadwigerConstant.History
