import HadwigerConstant.ReedSeymour.AbsorptionNeighbours

/-! # The odd-path absorption preserves the actual egg decomposition -/

set_option autoImplicit false
namespace HadwigerConstant.ReedSeymour
open Graph
open scoped Classical
universe u
variable {V : Type u} [Fintype V] [DecidableEq V] {G : SimpleGraph V}

lemma absorptionCore_isEgg (w : V → ℝ) (P : VertexPartition V) {X A U : Finset V}
    (hX : X ∈ P.parts) (hA : A ∈ P.parts) (hAX : A ≠ X) (hU : U ⊆ X)
    (hEgg : IsEgg G w (A ∪ U)) (Y : OldPartCore P X) (hY : IsEgg G w Y.val.val) :
    IsEgg G w (absorptionCore (G := G) P hX hA hAX hU Y).val := by
  change IsEgg G w (absorbedOldPart A U Y.val.val)
  by_cases hYA : Y.val.val = A
  · rw [absorbedOldPart, if_pos hYA]
    exact hEgg
  · rw [absorbedOldPart, if_neg hYA]
    exact hY

lemma absorption_connected (w : V → ℝ) (P : VertexPartition V)
    (hP : EggDecomposition G w P) {X A U : Finset V}
    (hX : X ∈ P.parts) (hA : A ∈ P.parts) (hAX : A ≠ X) (hU : U ⊆ X)
    (hEgg : IsEgg G w (A ∪ U)) :
    ConnectedParts G (absorbPart (G := G) P X A hX hA U) := by
  intro Y
  rcases absorptionCore_or_residual P hX hA hAX hU Y with ⟨B, he⟩ | hY
  · rw [← he]
    change (G.induce (absorbedOldPart A U B.val.val : Set V)).Connected
    by_cases hBA : B.val.val = A
    · rw [absorbedOldPart, if_pos hBA]
      exact hEgg.connected
    · rw [absorbedOldPart, if_neg hBA]
      exact hP.1 B.val
  · exact inducedComponentPartition_connected G (X \ U) ⟨Y.val, hY⟩

lemma absorption_nonEgg_neighbour (w : V → ℝ) (P : VertexPartition V)
    (hP : EggDecomposition G w P) {X A U : Finset V}
    (hX : X ∈ P.parts) (hXegg : ¬ IsEgg G w X)
    (hA : A ∈ P.parts) (hAX : A ≠ X) (hXA : PartsTouch G X A) (hU : U ⊆ X)
    (hEgg : IsEgg G w (A ∪ U)) (Y : OldPartCore P X)
    (hYegg : ¬ IsEgg G w (absorptionCore (G := G) P hX hA hAX hU Y).val)
    (B : (absorbPart (G := G) P X A hX hA U).parts)
    (hYB : (touchingGraph (G := G) (absorbPart (G := G) P X A hX hA U)).Adj
      (absorptionCore (G := G) P hX hA hAX hU Y) B) :
    ∃ Z : OldPartCore P X, absorptionCore (G := G) P hX hA hAX hU Z = B := by
  rcases absorptionCore_or_residual P hX hA hAX hU B with h | hB
  · exact h
  · obtain ⟨Z, he, ht⟩ := absorption_residual_neighbour P hX hA hAX hXA hU B
      (absorptionCore (G := G) P hX hA hAX hU Y) hB hYB.symm
    have hZY := (absorptionCore (G := G) P hX hA hAX hU).injective he
    subst Z
    have hY := (nonEgg_neighbours w P hP hX hXegg).1 Y.val.val Y.val.property Y.property ht
    exact (hYegg (absorptionCore_isEgg w P hX hA hAX hU hEgg Y hY)).elim

/-- The first source refinement: absorb U into the neighbouring egg A,
then keep all connected residual components of X\\U as separate parts. -/
theorem absorbPart_eggDecomposition (w : V → ℝ) (P : VertexPartition V)
    (hP : EggDecomposition G w P) {X A U : Finset V}
    (hX : X ∈ P.parts) (hXegg : ¬ IsEgg G w X)
    (hA : A ∈ P.parts) (hAX : A ≠ X) (hXA : PartsTouch G X A) (hU : U ⊆ X)
    (hEgg : IsEgg G w (A ∪ U)) :
    EggDecomposition G w (absorbPart (G := G) P X A hX hA U) := by
  let f := absorptionCore (G := G) P hX hA hAX hU
  have hiff := absorptionCore_adj_iff w P hP hX hXegg hA hAX hXA hU
  refine ⟨absorption_connected w P hP hX hA hAX hU hEgg,
    absorption_elimination w P hP hX hXegg hA hAX hXA hU, ?_⟩
  intro B hBegg
  rcases absorptionCore_or_residual P hX hA hAX hU B with ⟨Y, he⟩ | hB
  · subst B
    have hYold : ¬ IsEgg G w Y.val.val := fun hh =>
      hBegg (absorptionCore_isEgg w P hX hA hAX hU hEgg Y hh)
    have hOld := hP.2.2 Y.val hYold
    have neigh (C : (absorbPart (G := G) P X A hX hA U).parts)
        (hYC : (touchingGraph (G := G) (absorbPart (G := G) P X A hX hA U)).Adj (f Y) C) :
        ∃ Z : OldPartCore P X, f Z = C :=
      absorption_nonEgg_neighbour w P hP hX hXegg hA hAX hXA hU hEgg Y hBegg C hYC
    constructor
    · intro C _ D _ hCD hYC hYD
      obtain ⟨C', rfl⟩ := neigh C hYC
      obtain ⟨D', rfl⟩ := neigh D hYD
      apply (hiff C' D').mpr
      have hYC' := (hiff Y C').mp hYC
      have hYD' := (hiff Y D').mp hYD
      exact hOld.1 C'.val (Finset.mem_univ _) D'.val (Finset.mem_univ _)
        (fun he => hCD (congrArg f (Subtype.ext he))) hYC' hYD'
    · intro C hYC
      obtain ⟨C', rfl⟩ := neigh C hYC
      exact absorptionCore_isEgg w P hX hA hAX hU hEgg C'
        (hOld.2 C'.val ((hiff Y C').mp hYC))
  · refine ⟨absorption_residual_simplicial w P hP hX hXegg hA hAX hXA hU B hB, ?_⟩
    intro C hBC
    obtain ⟨Y, rfl, ht⟩ := absorption_residual_neighbour P hX hA hAX hXA hU B C hB hBC
    exact absorptionCore_isEgg w P hX hA hAX hU hEgg Y
      ((nonEgg_neighbours w P hP hX hXegg).1 Y.val.val Y.val.property Y.property ht)

/-- Every old egg is retained or enlarged. The absorbed nonempty set U
strictly increases the union of egg vertices. -/
theorem absorbPart_support_strict (w : V → ℝ) (P : VertexPartition V) {X A U : Finset V}
    (hX : X ∈ P.parts) (hXegg : ¬ IsEgg G w X)
    (hA : A ∈ P.parts) (hAX : A ≠ X) (hU : U ⊆ X) (hne : U.Nonempty)
    (hEgg : IsEgg G w (A ∪ U)) :
    eggSupport G w P ⊂ eggSupport G w (absorbPart (G := G) P X A hX hA U) := by
  have hsub : eggSupport G w P ⊆ eggSupport G w (absorbPart (G := G) P X A hX hA U) := by
    intro v hv
    obtain ⟨Y, hY, hvY⟩ := (mem_eggSupport w P v).mp hv
    have hYX : Y.val ≠ X := fun he => hXegg (he ▸ hY)
    let B : OldPartCore P X := ⟨Y, hYX⟩
    exact (mem_eggSupport w _ v).mpr
      ⟨absorptionCore (G := G) P hX hA hAX hU B,
        absorptionCore_isEgg w P hX hA hAX hU hEgg B hY,
        absorbedOldPart_subset hvY⟩
  refine Finset.ssubset_iff_subset_ne.mpr ⟨hsub, ?_⟩
  intro he
  obtain ⟨v, hv⟩ := hne
  have hvnew : v ∈ eggSupport G w (absorbPart (G := G) P X A hX hA U) :=
    (mem_eggSupport w _ v).mpr
      ⟨⟨A ∪ U, (absorbPart_mem_iff P hX hA hAX hU).mpr (Or.inr (Or.inl rfl))⟩,
        hEgg, Finset.mem_union_right _ hv⟩
  obtain ⟨Y, hY, hvY⟩ := (mem_eggSupport w P v).mp (he.symm ▸ hvnew)
  exact hXegg ((P.eq_of_mem_parts Y.property hX hvY (hU hv)) ▸ hY)

theorem maximum_egg_no_absorption (w : V → ℝ) (P : VertexPartition V)
    (hP : EggDecomposition G w P)
    (hmax : ∀ Q : VertexPartition V, EggDecomposition G w Q →
      (eggSupport G w Q).card ≤ (eggSupport G w P).card)
    {X A U : Finset V} (hX : X ∈ P.parts) (hXegg : ¬ IsEgg G w X)
    (hA : A ∈ P.parts) (hAX : A ≠ X) (hXA : PartsTouch G X A)
    (hU : U ⊆ X) (hne : U.Nonempty) (hEgg : IsEgg G w (A ∪ U)) : False := by
  have he := absorbPart_eggDecomposition w P hP hX hXegg hA hAX hXA hU hEgg
  have hs := Finset.card_lt_card (absorbPart_support_strict w P hX hXegg hA hAX hU hne hEgg)
  exact (not_lt_of_ge (hmax _ he)) hs

end HadwigerConstant.ReedSeymour
