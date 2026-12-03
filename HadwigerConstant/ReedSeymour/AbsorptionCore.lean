import HadwigerConstant.ReedSeymour.AbsorptionPartition
import HadwigerConstant.ReedSeymour.RefinementElimination

/-! # The old touching core is preserved by absorption -/

set_option autoImplicit false
namespace HadwigerConstant.ReedSeymour
open Graph
open scoped Classical
universe u
variable {V : Type u} [Fintype V] [DecidableEq V] {G : SimpleGraph V}

abbrev OldPartCore (P : VertexPartition V) (X : Finset V) :=
  {Y : P.parts // Y.val ≠ X}

noncomputable def absorptionCore (P : VertexPartition V) {X A U : Finset V}
    (hX : X ∈ P.parts) (hA : A ∈ P.parts) (hAX : A ≠ X) (hU : U ⊆ X) :
    OldPartCore P X ↪ (absorbPart (G := G) P X A hX hA U).parts where
  toFun Y := ⟨absorbedOldPart A U Y.val.val,
    absorbedOldPart_mem P hX hA hAX Y.val.property Y.property hU⟩
  inj' := by
    intro Y Z he
    have hval := congrArg (fun B : (absorbPart (G := G) P X A hX hA U).parts => B.val) he
    have hr := congrArg (fun S : Finset V => S \ X) hval
    rw [absorbedOldPart_recover P hX hA hAX Y.val.property Y.property hU,
      absorbedOldPart_recover P hX hA hAX Z.val.property Z.property hU] at hr
    exact Subtype.ext (Subtype.ext hr)

omit [Fintype V] in
lemma partsTouch_union_left {A B C : Finset V} :
    PartsTouch G (A ∪ B) C ↔ PartsTouch G A C ∨ PartsTouch G B C := by
  constructor
  · rintro ⟨x, hx, y, hy, hxy⟩
    rcases Finset.mem_union.mp hx with ha | hb
    · exact Or.inl ⟨x, ha, y, hy, hxy⟩
    · exact Or.inr ⟨x, hb, y, hy, hxy⟩
  · rintro (⟨x, hx, y, hy, hxy⟩ | ⟨x, hx, y, hy, hxy⟩)
    · exact ⟨x, Finset.mem_union_left _ hx, y, hy, hxy⟩
    · exact ⟨x, Finset.mem_union_right _ hx, y, hy, hxy⟩

lemma absorbedOldPart_touch_iff (w : V → ℝ) (P : VertexPartition V)
    (hP : EggDecomposition G w P) {X A U Y Z : Finset V}
    (hX : X ∈ P.parts) (hXegg : ¬ IsEgg G w X)
    (hA : A ∈ P.parts) (hAX : A ≠ X) (hXA : PartsTouch G X A)
    (hU : U ⊆ X) (hY : Y ∈ P.parts) (hYX : Y ≠ X)
    (hZ : Z ∈ P.parts) (hZX : Z ≠ X) (hYZ : Y ≠ Z) :
    PartsTouch G (absorbedOldPart A U Y) (absorbedOldPart A U Z) ↔ PartsTouch G Y Z := by
  constructor
  · intro h
    by_cases hYA : Y = A
    · subst Y
      have hZA : Z ≠ A := Ne.symm hYZ
      simp only [absorbedOldPart, ite_true, if_neg hZA] at h
      rcases partsTouch_union_left.mp h with h | h
      · exact h
      · exact (nonEgg_neighbours w P hP hX hXegg).2 A hA Z hZ hAX hZX hYZ hXA
          (h.mono hU (Finset.Subset.refl _))
    · by_cases hZA : Z = A
      · subst Z
        have h' : PartsTouch G (A ∪ U) Y := by
          simpa only [absorbedOldPart, if_neg hYA, ite_true] using h.symm
        rcases partsTouch_union_left.mp h' with h' | h'
        · exact h'.symm
        · exact ((nonEgg_neighbours w P hP hX hXegg).2 A hA Y hY hAX hYX
            (Ne.symm hYZ) hXA (h'.mono hU (Finset.Subset.refl _))).symm
      · simpa only [absorbedOldPart, if_neg hYA, if_neg hZA] using h
  · intro h
    exact h.mono absorbedOldPart_subset absorbedOldPart_subset

lemma absorptionCore_adj_iff (w : V → ℝ) (P : VertexPartition V)
    (hP : EggDecomposition G w P) {X A U : Finset V}
    (hX : X ∈ P.parts) (hXegg : ¬ IsEgg G w X)
    (hA : A ∈ P.parts) (hAX : A ≠ X) (hXA : PartsTouch G X A) (hU : U ⊆ X)
    (Y Z : OldPartCore P X) :
    (touchingGraph (G := G) (absorbPart (G := G) P X A hX hA U)).Adj
      (absorptionCore P hX hA hAX hU Y) (absorptionCore P hX hA hAX hU Z) ↔
      ((touchingGraph (G := G) P).induce {Y : P.parts | Y.val ≠ X}).Adj Y Z := by
  constructor
  · intro h
    have hne : Y ≠ Z := fun he => h.1 (congrArg (absorptionCore P hX hA hAX hU) he)
    refine ⟨(fun he => hne (Subtype.ext he)), ?_⟩
    exact (absorbedOldPart_touch_iff w P hP hX hXegg hA hAX hXA hU
      Y.val.property Y.property Z.val.property Z.property
      (fun he => hne (Subtype.ext (Subtype.ext he)))).mp h.2
  · intro h
    have hne : Y ≠ Z := fun he => h.1 (congrArg Subtype.val he)
    refine ⟨fun he => hne ((absorptionCore P hX hA hAX hU).injective he), ?_⟩
    exact (absorbedOldPart_touch_iff w P hP hX hXegg hA hAX hXA hU
      Y.val.property Y.property Z.val.property Z.property
      (fun he => hne (Subtype.ext (Subtype.ext he)))).mpr h.2

end HadwigerConstant.ReedSeymour
