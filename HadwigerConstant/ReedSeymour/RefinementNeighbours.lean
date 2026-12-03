import HadwigerConstant.ReedSeymour.RefinementParts

/-! # Literal touching relations in the one-part refinement -/

set_option autoImplicit false
namespace HadwigerConstant.ReedSeymour
open Graph
open scoped Classical
universe u
variable {V : Type u} [Fintype V] [DecidableEq V] {G : SimpleGraph V}

def PartsTouch (G : SimpleGraph V) (A B : Finset V) : Prop :=
  ∃ x ∈ A, ∃ y ∈ B, G.Adj x y

omit [Fintype V] [DecidableEq V] in
lemma PartsTouch.symm {A B : Finset V} (h : PartsTouch G A B) : PartsTouch G B A := by
  obtain ⟨x, hx, y, hy, hxy⟩ := h
  exact ⟨y, hy, x, hx, hxy.symm⟩

omit [Fintype V] [DecidableEq V] in
lemma PartsTouch.mono {A B C D : Finset V} (h : PartsTouch G A B)
    (hAC : A ⊆ C) (hBD : B ⊆ D) : PartsTouch G C D := by
  obtain ⟨x, hx, y, hy, hxy⟩ := h
  exact ⟨x, hAC hx, y, hBD hy, hxy⟩

lemma nonEgg_neighbours (w : V → ℝ) (P : VertexPartition V)
    (hP : EggDecomposition G w P) {X : Finset V} (hX : X ∈ P.parts)
    (hne : ¬ IsEgg G w X) :
    (∀ Y ∈ P.parts, Y ≠ X → PartsTouch G X Y → IsEgg G w Y) ∧
    (∀ Y ∈ P.parts, ∀ Z ∈ P.parts, Y ≠ X → Z ≠ X → Y ≠ Z →
      PartsTouch G X Y → PartsTouch G X Z → PartsTouch G Y Z) := by
  have h := hP.2.2 ⟨X, hX⟩ hne
  constructor
  · intro Y hY hYX ht
    exact h.2 ⟨Y, hY⟩ ⟨(fun he => hYX (congrArg Subtype.val he).symm), ht⟩
  · intro Y hY Z hZ hYX hZX hYZ htY htZ
    have hh := h.1 ⟨Y, hY⟩ (Finset.mem_univ _) ⟨Z, hZ⟩ (Finset.mem_univ _)
      (fun he => hYZ (congrArg Subtype.val he))
      ⟨(fun he => hYX (congrArg Subtype.val he).symm), htY⟩
      ⟨(fun he => hZX (congrArg Subtype.val he).symm), htZ⟩
    exact hh.2

/-- The only neighbours of a residual component are the new piece and
old neighbours of the removed piece. -/
lemma refinePart_residual_neighbour (P : VertexPartition V) {X U : Finset V}
    (hX : X ∈ P.parts) (hU : U ⊆ X) (hne : U.Nonempty)
    (Z Y : (refinePart (G := G) P X hX U).parts)
    (hZ : Z.val ∈ (inducedComponentPartition G (X \ U)).parts)
    (hZY : (touchingGraph (G := G) (refinePart (G := G) P X hX U)).Adj Z Y) :
    Y.val = U ∨ (Y.val ∈ P.parts ∧ Y.val ≠ X ∧ PartsTouch G X Y.val) := by
  rcases (refinePart_mem_iff P hX hU hne).mp Y.property with h | he | hY
  · right
    exact ⟨h.1, h.2, PartsTouch.mono hZY.2
      (((inducedComponentPartition G (X \ U)).subset hZ).trans Finset.sdiff_subset)
      (Finset.Subset.refl _)⟩
  · exact Or.inl he
  · obtain ⟨hneZY, x, hx, y, hy, hxy⟩ := hZY
    have hne' : (⟨Z.val, hZ⟩ : (inducedComponentPartition G (X \ U)).parts) ≠ ⟨Y.val, hY⟩ := by
      intro he
      have hval : Z.val = Y.val := congrArg
        (fun a : (inducedComponentPartition G (X \ U)).parts => a.val) he
      exact hneZY (Subtype.ext hval)
    exact (inducedComponentPartition_anticomplete G (X \ U) ⟨Z.val, hZ⟩ ⟨Y.val, hY⟩
      hne' x hx y hy hxy).elim

/-- A residual component is simplicial because the old neighbours form
a clique and all of them touch the new piece. -/
theorem refinePart_residual_simplicial (w : V → ℝ) (P : VertexPartition V)
    (hP : EggDecomposition G w P) {X U : Finset V} (hX : X ∈ P.parts)
    (hU : U ⊆ X) (hne : U.Nonempty) (hXegg : ¬ IsEgg G w X)
    (hHit : ∀ Y ∈ P.parts, Y ≠ X → PartsTouch G X Y → PartsTouch G U Y)
    (Z : (refinePart (G := G) P X hX U).parts)
    (hZ : Z.val ∈ (inducedComponentPartition G (X \ U)).parts) :
    SimplicialOn (touchingGraph (G := G) (refinePart (G := G) P X hX U)) Finset.univ Z := by
  intro A _ B _ hAB hZA hZB
  have ha := refinePart_residual_neighbour P hX hU hne Z A hZ hZA
  have hb := refinePart_residual_neighbour P hX hU hne Z B hZ hZB
  refine ⟨hAB, ?_⟩
  rcases ha with ha | ⟨ha, haX, htA⟩
  · rcases hb with hb | ⟨hb, hbX, htB⟩
    · exact (hAB (Subtype.ext (ha.trans hb.symm))).elim
    · rw [ha]
      exact hHit B.val hb hbX htB
  · rcases hb with hb | ⟨hb, hbX, htB⟩
    · rw [hb]
      exact (hHit A.val ha haX htA).symm
    · exact (nonEgg_neighbours w P hP hX hXegg).2 A.val ha B.val hb haX hbX
        (fun he => hAB (Subtype.ext he)) htA htB

end HadwigerConstant.ReedSeymour
