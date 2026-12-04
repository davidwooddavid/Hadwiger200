import Mathlib

/-!
# Choosing the star neighbours

This file proves the greedy neighbour-selection step in Lemma
`root:junctionstars` (10.4). The fixed forbidden vertices and the total
number of future selections fit within the degree budget, so every
individual selection excludes strictly fewer vertices than that budget.
-/

set_option autoImplicit false

namespace HadwigerConstant.Graph

universe u v
variable {V : Type u} {I : Type v} [Fintype V] [Fintype I]
  [DecidableEq V] [DecidableEq I] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- The greedy star-neighbour selection in Lemma `root:junctionstars`.
Several demands may have the same centre. All selected neighbours are
distinct and avoid the entire fixed set of forbidden endpoints. -/
theorem distinct_neighbours_avoiding (center : I → V) (D : Finset V) (b : ℕ)
    (hdegree : ∀ i, b ≤ G.degree (center i)) (hbudget : D.card + Fintype.card I ≤ b) :
    ∃ f : I → V, Function.Injective f ∧ ∀ i, G.Adj (center i) (f i) ∧ f i ∉ D := by
  classical
  have hpartial (S : Finset I) : ∃ f : I → V,
      Set.InjOn f (S : Set I) ∧ ∀ i ∈ S, G.Adj (center i) (f i) ∧ f i ∉ D := by
    induction S using Finset.induction_on with
    | empty => exact ⟨center, by simp [Set.InjOn], by simp⟩
    | @insert i S hi ih =>
        obtain ⟨f, hfi, hf⟩ := ih
        have hcard : S.card + 1 ≤ Fintype.card I := by
          simpa [Finset.card_insert_of_notMem hi] using Finset.card_le_univ (insert i S)
        let forbidden := D ∪ S.image f
        have hforbid : forbidden.card < b := by
          have hu := Finset.card_union_le D (S.image f)
          have himage : (S.image f).card ≤ S.card := Finset.card_image_le
          dsimp [forbidden]
          omega
        have hnot : ¬ G.neighborFinset (center i) ⊆ forbidden := by
          intro hsub
          have hle := Finset.card_le_card hsub
          rw [G.card_neighborFinset_eq_degree] at hle
          have hd := hdegree i
          omega
        obtain ⟨x, hx, hxf⟩ := Finset.not_subset.mp hnot
        have hxD : x ∉ D := fun h => hxf (Finset.mem_union_left _ h)
        have hximage : x ∉ S.image f := fun h => hxf (Finset.mem_union_right _ h)
        have hadj : G.Adj (center i) x := by simpa using hx
        let g := Function.update f i x
        refine ⟨g, ?_, ?_⟩
        · intro a ha c hc heq
          by_cases hai : a = i
          · subst a
            by_cases hci : c = i
            · exact hci.symm
            · exfalso
              apply hximage
              refine Finset.mem_image.mpr ⟨c, ?_, ?_⟩
              · simpa [hci] using hc
              · simpa [g, hci] using heq.symm
          · by_cases hci : c = i
            · subst c
              exfalso
              apply hximage
              refine Finset.mem_image.mpr ⟨a, ?_, ?_⟩
              · simpa [hai] using ha
              · simpa [g, hai] using heq
            · apply hfi
              · simpa [hai] using ha
              · simpa [hci] using hc
              · simpa [g, hai, hci] using heq
        · intro a ha
          by_cases hai : a = i
          · subst a
            simpa [g] using And.intro hadj hxD
          · have haS : a ∈ S := by simpa [hai] using ha
            simpa [g, hai] using hf a haS
  obtain ⟨f, hfi, hf⟩ := hpartial Finset.univ
  exact ⟨f, (fun _ _ h => hfi (Finset.mem_univ _) (Finset.mem_univ _) h),
    fun i => hf i (Finset.mem_univ _)⟩

end HadwigerConstant.Graph
