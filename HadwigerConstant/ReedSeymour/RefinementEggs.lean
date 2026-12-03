import HadwigerConstant.ReedSeymour.RefinementPattern

/-! # The new partition is an egg decomposition with larger support -/

set_option autoImplicit false
namespace HadwigerConstant.ReedSeymour
open Graph
open scoped Classical
universe u
variable {V : Type u} [Fintype V] [DecidableEq V] {G : SimpleGraph V}

/-- A non-egg old part has no neighbour among the vertices replacing X.
Otherwise the old non-egg part would be adjacent to the non-egg X. -/
lemma refinePart_nonEgg_old_neighbour (w : V → ℝ) (P : VertexPartition V)
    (hP : EggDecomposition G w P) {X U : Finset V} (hX : X ∈ P.parts)
    (hU : U ⊆ X) (hne : U.Nonempty) (hXegg : ¬ IsEgg G w X)
    (A B : (refinePart (G := G) P X hX U).parts)
    (hA : A.val ∈ P.parts) (hAX : A.val ≠ X) (hAegg : ¬ IsEgg G w A.val)
    (hab : (touchingGraph (G := G) (refinePart (G := G) P X hX U)).Adj A B) :
    B.val ∈ P.parts ∧ B.val ≠ X := by
  by_contra hB
  have hBX := refinePart_new_subset P hX hU hne B.property hB
  have ht : PartsTouch G A.val X := PartsTouch.mono hab.2 (Finset.Subset.refl _) hBX
  exact hXegg ((hP.2.2 ⟨A.val, hA⟩ hAegg).2 ⟨X, hX⟩
    ⟨(fun he => hAX (congrArg (fun x : P.parts => x.val) he)), ht⟩)

/-- The exact final replacement in Reed--Seymour: a connected egg meeting
each old neighbouring piece replaces a non-egg, with all residual
components retained as actual pieces. -/
theorem refinePart_eggDecomposition (w : V → ℝ) (P : VertexPartition V)
    (hP : EggDecomposition G w P) {X U : Finset V} (hX : X ∈ P.parts)
    (hU : U ⊆ X) (hne : U.Nonempty) (hXegg : ¬ IsEgg G w X)
    (hUegg : IsEgg G w U)
    (hHit : ∀ Y ∈ P.parts, Y ≠ X → PartsTouch G X Y → PartsTouch G U Y) :
    EggDecomposition G w (refinePart (G := G) P X hX U) := by
  refine ⟨refinePart_connected P hX hU hne hP.1 hUegg.connected,
    refinePart_elimination w P hP hX hU hne hXegg hHit, ?_⟩
  intro A hAegg
  rcases (refinePart_mem_iff P hX hU hne).mp A.property with hA | he | hA
  · have hOld := hP.2.2 ⟨A.val, hA.1⟩ hAegg
    have oldNeighbour (B : (refinePart (G := G) P X hX U).parts)
        (hab : (touchingGraph (G := G) (refinePart (G := G) P X hX U)).Adj A B) :
        B.val ∈ P.parts ∧ B.val ≠ X :=
      refinePart_nonEgg_old_neighbour w P hP hX hU hne hXegg A B hA.1 hA.2 hAegg hab
    constructor
    · intro B _ C _ hBC hAB hAC
      have hB := oldNeighbour B hAB
      have hC := oldNeighbour C hAC
      have hh := hOld.1 ⟨B.val, hB.1⟩ (Finset.mem_univ _) ⟨C.val, hC.1⟩ (Finset.mem_univ _)
        (fun he => hBC (Subtype.ext (congrArg (fun x : P.parts => x.val) he)))
        ⟨(fun he => hAB.1 (Subtype.ext (congrArg (fun x : P.parts => x.val) he))), hAB.2⟩
        ⟨(fun he => hAC.1 (Subtype.ext (congrArg (fun x : P.parts => x.val) he))), hAC.2⟩
      exact ⟨hBC, hh.2⟩
    · intro B hAB
      have hB := oldNeighbour B hAB
      exact hOld.2 ⟨B.val, hB.1⟩
        ⟨(fun he => hAB.1 (Subtype.ext (congrArg (fun x : P.parts => x.val) he))), hAB.2⟩
  · apply (hAegg ?_).elim
    rw [he]
    exact hUegg
  · refine ⟨refinePart_residual_simplicial w P hP hX hU hne hXegg hHit A hA, ?_⟩
    intro B hAB
    rcases refinePart_residual_neighbour P hX hU hne A B hA hAB with he | ⟨hB, hBX, ht⟩
    · rw [he]
      exact hUegg
    · exact (nonEgg_neighbours w P hP hX hXegg).1 B.val hB hBX ht

/-- A maximum-support decomposition cannot have a non-egg part containing
an egg that meets all the neighbouring pieces. -/
theorem maximum_egg_no_transversal (w : V → ℝ) (P : VertexPartition V)
    (hP : EggDecomposition G w P)
    (hmax : ∀ Q : VertexPartition V, EggDecomposition G w Q →
      (eggSupport G w Q).card ≤ (eggSupport G w P).card)
    {X U : Finset V} (hX : X ∈ P.parts) (hU : U ⊆ X) (hne : U.Nonempty)
    (hXegg : ¬ IsEgg G w X) (hUegg : IsEgg G w U)
    (hHit : ∀ Y ∈ P.parts, Y ≠ X → PartsTouch G X Y → PartsTouch G U Y) : False := by
  have he := refinePart_eggDecomposition w P hP hX hU hne hXegg hUegg hHit
  have hs := Finset.card_lt_card (refinePart_support_strict w P hX hU hne hXegg hUegg)
  exact (not_lt_of_ge (hmax _ he)) hs

end HadwigerConstant.ReedSeymour
