import HadwigerConstant.ReedSeymour.RefinementNeighbours

/-! # Elimination for the literal one-part refinement -/

set_option autoImplicit false
namespace HadwigerConstant.ReedSeymour
open Graph
open scoped Classical
universe u
variable {V : Type u} [Fintype V] [DecidableEq V] {G : SimpleGraph V}

theorem refinePart_elimination (w : V → ℝ) (P : VertexPartition V)
    (hP : EggDecomposition G w P) {X U : Finset V} (hX : X ∈ P.parts)
    (hU : U ⊆ X) (hne : U.Nonempty) (hXegg : ¬ IsEgg G w X)
    (hHit : ∀ Y ∈ P.parts, Y ≠ X → PartsTouch G X Y → PartsTouch G U Y) :
    HasSimplicialElimination
      (touchingGraph (G := G) (refinePart (G := G) P X hX U)) := by
  intro S hS
  by_cases hres : ∃ Z ∈ S, Z.val ∈ (inducedComponentPartition G (X \ U)).parts
  · obtain ⟨Z, hZS, hZres⟩ := hres
    exact ⟨Z, hZS, (refinePart_residual_simplicial w P hP hX hU hne hXegg hHit Z hZres).mono
      (Finset.subset_univ _)⟩
  · have hOld {Z : (refinePart (G := G) P X hX U).parts} (hZS : Z ∈ S)
        (hZU : Z.val ≠ U) : Z.val ∈ P.parts ∧ Z.val ≠ X := by
      rcases (refinePart_mem_iff P hX hU hne).mp Z.property with h | he | h
      · exact h
      · exact (hZU he).elim
      · exact (hres ⟨Z, hZS, h⟩).elim
    by_cases hUS : ∃ Z ∈ S, Z.val = U
    · obtain ⟨Z, hZS, hZU⟩ := hUS
      refine ⟨Z, hZS, ?_⟩
      intro A hA B hB hAB hZA hZB
      have haU : A.val ≠ U := fun he => hZA.1 (Subtype.ext (hZU.trans he.symm))
      have hbU : B.val ≠ U := fun he => hZB.1 (Subtype.ext (hZU.trans he.symm))
      have ha := hOld hA haU
      have hb := hOld hB hbU
      have htA : PartsTouch G X A.val := by
        have ht : PartsTouch G U A.val := by simpa only [PartsTouch, hZU] using hZA.2
        exact ht.mono hU (Finset.Subset.refl _)
      have htB : PartsTouch G X B.val := by
        have ht : PartsTouch G U B.val := by simpa only [PartsTouch, hZU] using hZB.2
        exact ht.mono hU (Finset.Subset.refl _)
      exact ⟨hAB, (nonEgg_neighbours w P hP hX hXegg).2 A.val ha.1 B.val hb.1
        ha.2 hb.2 (fun he => hAB (Subtype.ext he)) htA htB⟩
    · have hOldAll (Z : (refinePart (G := G) P X hX U).parts) (hZS : Z ∈ S) :
          Z.val ∈ P.parts ∧ Z.val ≠ X := hOld hZS (fun he => hUS ⟨Z, hZS, he⟩)
      let T : Finset P.parts := Finset.univ.filter (fun Y => ∃ Z ∈ S, Z.val = Y.val)
      have hT : T.Nonempty := by
        obtain ⟨Z, hZS⟩ := hS
        exact ⟨⟨Z.val, (hOldAll Z hZS).1⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, Z, hZS, rfl⟩⟩
      obtain ⟨Y, hYT, hs⟩ := hP.2.1 T hT
      obtain ⟨Z, hZS, hZY⟩ := (Finset.mem_filter.mp hYT).2
      refine ⟨Z, hZS, ?_⟩
      intro A hA B hB hAB hZA hZB
      let Aold : P.parts := ⟨A.val, (hOldAll A hA).1⟩
      let Bold : P.parts := ⟨B.val, (hOldAll B hB).1⟩
      have hAT : Aold ∈ T := Finset.mem_filter.mpr ⟨Finset.mem_univ _, A, hA, rfl⟩
      have hBT : Bold ∈ T := Finset.mem_filter.mpr ⟨Finset.mem_univ _, B, hB, rfl⟩
      have hYA : (touchingGraph (G := G) P).Adj Y Aold := by
        refine ⟨?_, ?_⟩
        · intro he
          exact hZA.1 (Subtype.ext (hZY.trans (congrArg Subtype.val he)))
        · simpa only [← hZY] using hZA.2
      have hYB : (touchingGraph (G := G) P).Adj Y Bold := by
        refine ⟨?_, ?_⟩
        · intro he
          exact hZB.1 (Subtype.ext (hZY.trans (congrArg Subtype.val he)))
        · simpa only [← hZY] using hZB.2
      have hh := hs Aold hAT Bold hBT
        (fun he => hAB (Subtype.ext (congrArg (fun x : P.parts => x.val) he))) hYA hYB
      exact ⟨hAB, hh.2⟩

end HadwigerConstant.ReedSeymour
