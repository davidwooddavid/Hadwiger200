import HadwigerConstant.ReedSeymour.AbsorptionCore

/-! # The new residual pieces are simplicial in the absorbed pattern -/

set_option autoImplicit false
namespace HadwigerConstant.ReedSeymour
open Graph
open scoped Classical
universe u
variable {V : Type u} [Fintype V] [DecidableEq V] {G : SimpleGraph V}

lemma absorptionCore_or_residual (P : VertexPartition V) {X A U : Finset V}
    (hX : X ∈ P.parts) (hA : A ∈ P.parts) (hAX : A ≠ X) (hU : U ⊆ X)
    (Y : (absorbPart (G := G) P X A hX hA U).parts) :
    (∃ Z : OldPartCore P X, absorptionCore P hX hA hAX hU Z = Y) ∨
      Y.val ∈ (inducedComponentPartition G (X \ U)).parts := by
  rcases (absorbPart_mem_iff P hX hA hAX hU).mp Y.property with h | he | h
  · left
    refine ⟨⟨⟨Y.val, h.1⟩, h.2.1⟩, ?_⟩
    apply Subtype.ext
    exact if_neg h.2.2
  · left
    refine ⟨⟨⟨A, hA⟩, hAX⟩, ?_⟩
    apply Subtype.ext
    change absorbedOldPart A U A = Y.val
    simp only [absorbedOldPart, ite_true]
    exact he.symm
  · exact Or.inr h

lemma absorption_residual_neighbour (P : VertexPartition V) {X A U : Finset V}
    (hX : X ∈ P.parts) (hA : A ∈ P.parts) (hAX : A ≠ X) (hXA : PartsTouch G X A)
    (hU : U ⊆ X) (Z Y : (absorbPart (G := G) P X A hX hA U).parts)
    (hZ : Z.val ∈ (inducedComponentPartition G (X \ U)).parts)
    (hZY : (touchingGraph (G := G) (absorbPart (G := G) P X A hX hA U)).Adj Z Y) :
    ∃ B : OldPartCore P X, absorptionCore P hX hA hAX hU B = Y ∧
      PartsTouch G X B.val.val := by
  rcases absorptionCore_or_residual P hX hA hAX hU Y with ⟨B, he⟩ | hY
  · refine ⟨B, he, ?_⟩
    by_cases hBA : B.val.val = A
    · exact hBA ▸ hXA
    · have ht : PartsTouch G Z.val B.val.val := by
        rw [← he] at hZY
        simpa only [PartsTouch, absorptionCore, Function.Embedding.coeFn_mk, absorbedOldPart, if_neg hBA]
          using hZY.2
      exact ht.mono (((inducedComponentPartition G (X \ U)).subset hZ).trans Finset.sdiff_subset)
        (Finset.Subset.refl _)
  · obtain ⟨hne, x, hx, y, hy, hxy⟩ := hZY
    have hne' : (⟨Z.val, hZ⟩ : (inducedComponentPartition G (X \ U)).parts) ≠ ⟨Y.val, hY⟩ := by
      intro he
      have hv : Z.val = Y.val := congrArg
        (fun B : (inducedComponentPartition G (X \ U)).parts => B.val) he
      exact hne (Subtype.ext hv)
    exact (inducedComponentPartition_anticomplete G (X \ U) ⟨Z.val, hZ⟩ ⟨Y.val, hY⟩
      hne' x hx y hy hxy).elim

theorem absorption_residual_simplicial (w : V → ℝ) (P : VertexPartition V)
    (hP : EggDecomposition G w P) {X A U : Finset V}
    (hX : X ∈ P.parts) (hXegg : ¬ IsEgg G w X)
    (hA : A ∈ P.parts) (hAX : A ≠ X) (hXA : PartsTouch G X A) (hU : U ⊆ X)
    (Z : (absorbPart (G := G) P X A hX hA U).parts)
    (hZ : Z.val ∈ (inducedComponentPartition G (X \ U)).parts) :
    SimplicialOn (touchingGraph (G := G) (absorbPart (G := G) P X A hX hA U)) Finset.univ Z := by
  intro B _ C _ hBC hZB hZC
  obtain ⟨B', heB, htB⟩ := absorption_residual_neighbour P hX hA hAX hXA hU Z B hZ hZB
  obtain ⟨C', heC, htC⟩ := absorption_residual_neighbour P hX hA hAX hXA hU Z C hZ hZC
  rw [← heB, ← heC]
  apply (absorptionCore_adj_iff w P hP hX hXegg hA hAX hXA hU B' C').mpr
  have hne : B'.val.val ≠ C'.val.val := by
    intro he
    apply hBC
    exact heB.symm.trans ((congrArg (absorptionCore P hX hA hAX hU)
      (Subtype.ext (Subtype.ext he))).trans heC)
  refine ⟨fun he => hne (congrArg (fun Y : P.parts => Y.val) he), ?_⟩
  exact (nonEgg_neighbours w P hP hX hXegg).2 B'.val.val B'.val.property
    C'.val.val C'.val.property B'.property C'.property hne htB htC

theorem absorption_elimination (w : V → ℝ) (P : VertexPartition V)
    (hP : EggDecomposition G w P) {X A U : Finset V}
    (hX : X ∈ P.parts) (hXegg : ¬ IsEgg G w X)
    (hA : A ∈ P.parts) (hAX : A ≠ X) (hXA : PartsTouch G X A) (hU : U ⊆ X) :
    HasSimplicialElimination
      (touchingGraph (G := G) (absorbPart (G := G) P X A hX hA U)) := by
  apply elimination_of_embedded_core (absorptionCore P hX hA hAX hU)
    (absorptionCore_adj_iff w P hP hX hXegg hA hAX hXA hU)
    (hP.2.1.induce {Y : P.parts | Y.val ≠ X})
  intro Z hZ
  rcases absorptionCore_or_residual P hX hA hAX hU Z with ⟨B, he⟩ | hres
  · exact (hZ B he).elim
  · exact absorption_residual_simplicial w P hP hX hXegg hA hAX hXA hU Z hres

end HadwigerConstant.ReedSeymour
