import HadwigerConstant.Paths.WeightedAugmentation
import HadwigerConstant.Paths.WeightedFlowCycles

/-!
# Paper Lemma 6.6, all three conclusions and the minimum objective

The saved system, arbitrary feasible mixed system, actual minimum,
zero-cost initial flow, signed residual augmentation, deleted set and
all induced-subset density bounds are assembled here. The augmentation
overlap count is the literal residual-flow conservation argument proved
in the preceding modules.
-/

set_option autoImplicit false

namespace HadwigerConstant.Paths.RelativeAugmentation

open scoped Classical
open Graph
open WeightedSplit

universe u
variable {V : Type u} [Fintype V] {G : SimpleGraph V} {W C T : Finset V}

/-- Paper `path:weighted` (Lemma 6.6), with a = |W| and the exact saved set K. -/
theorem weighted_augmentation
    (Q : PathSystem G (W : Set V) (T : Set V) W.card)
    (hQ : Menger.IsABSystem Q) (havoid : ∀ v ∈ Q.vertices, v ∉ C)
    (hCT : Disjoint C T) (ha : 1 ≤ W.card)
    (hfeasible : Nonempty (MixedSystem G W C T W.card)) :
    let K := T ∪ MinCost.systemVertices Q
    ∃ P : MixedSystem G W C T W.card, ∃ E : Finset V,
      P.IsMinimumWeight K ∧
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
  obtain ⟨P, hP⟩ := MixedSystem.exists_minimum_weight K hfeasible
  obtain ⟨C₀⟩ := minimum_has_certificate K P hP ha
  refine ⟨P, C₀.deleted, hP, C₀.deleted_subset, C₀.deleted_card P₀ hK hCK, ?_, ?_, ?_⟩
  · exact C₀.unused_C_no_neighbor hTK hCK
  · intro v hvK hvC hvP i
    exact hP.positive_neighborsOn_le_three P K hWK hTK v hvP hvK hvC i
  · exact C₀.new_vertices_density P₀ hK hTK ha

assert_no_sorry weighted_augmentation
#print axioms weighted_augmentation

end HadwigerConstant.Paths.RelativeAugmentation
