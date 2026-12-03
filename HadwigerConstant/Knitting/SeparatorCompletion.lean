import HadwigerConstant.Knitting.Contained
import HadwigerConstant.Knitting.PortTransfer
import HadwigerConstant.Knitting.InducedGood

/-!
# The separator-completion transfer

This is the completion observation in Section4. The source graph adds a
clique on A∩B. Ports in that intersection are realised in B, and the retained
outside components are then attached using only original graph edges.
-/

set_option autoImplicit false
namespace HadwigerConstant.Knitting

open Graph
open scoped Classical
universe u
variable {V : Type u} [DecidableEq V] {G : SimpleGraph V}

/-- Complete a specified separator to a clique, on the same ambient vertex type.
Containment in A below makes its induced A-subgraph precisely the paper's G_A. -/
def cliqueCompletion (G : SimpleGraph V) (X : Finset V) : SimpleGraph V where
  Adj v w := G.Adj v w ∨ v ≠ w ∧ v ∈ X ∧ w ∈ X
  symm := ⟨by
    intro v w h
    rcases h with h | ⟨hne, hv, hw⟩
    · exact Or.inl h.symm
    · exact Or.inr ⟨hne.symm, hw, hv⟩⟩
  loopless := ⟨by intro v h; rcases h with h | h; exact G.loopless.irrefl v h; exact h.1 rfl⟩

omit [DecidableEq V] in
lemma cliqueCompletion_original_of_outside (X : Finset V) {v w : V} (hv : v ∉ X)
    (h : (cliqueCompletion G X).Adj v w) : G.Adj v w := by
  rcases h with h | h
  · exact h
  · exact (hv h.2.1).elim

/-- The full connected-set operation in the completion observation, for one
fixed admissible partition. All containment and cross-disjointness are explicit. -/
theorem transfer_completed_realisation (A B S : Finset V) {a s : ℕ} (hs : 1 ≤ s)
    (hB : GoodWithin G (B : Set V) (A ∩ B) a s)
    (P : Finpartition S) (hP : Admissible P a s)
    (R : ContainedRealisation (cliqueCompletion G (A ∩ B)) (A : Set V)
      (fun p : P.parts => p.val)) :
    Nonempty (ContainedRealisation G ((A ∪ B : Finset V) : Set V) (fun p : P.parts => p.val)) := by
  let H := cliqueCompletion G (A ∩ B)
  let X : Set V := (A ∩ B : Finset V)
  let I : Type u := {p : P.parts // (R.model.branch p ∩ X).Nonempty}
  letI : Fintype I := Fintype.ofFinite _
  letI : DecidableEq I := Classical.decEq _
  let Q (i : I) : Graph.BranchPortData H (R.model.branch i.val) X i.val.val :=
    branchPortData _ _ _ (R.model.connected i.val) i.property (R.contains i.val)
  let ports (i : I) : Finset V := (Q i).terminals.image Subtype.val
  have hport_mem (i : I) {v : V} (hv : v ∈ ports i) : v ∈ R.model.branch i.val := by
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hv
    exact (Q i).terminals_in_branch p hp
  have hport_subset (i : I) : ports i ⊆ A ∩ B := by
    intro v hv
    obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp hv
    exact p.property
  have hcard (i : I) : (ports i).card ≤ i.val.val.card := by
    have hpos : 1 ≤ i.val.val.card := Finset.card_pos.mpr (P.nonempty_of_mem_parts i.val.property)
    have h := (Q i).card_le
    rw [max_eq_right hpos] at h
    simpa [ports, Finset.card_image_of_injective _ Subtype.val_injective] using h
  have hports_nonempty (i : I) : (ports i).Nonempty := Finset.image_nonempty.mpr (Q i).nonempty
  have hports_disjoint : Pairwise fun i j => Disjoint (ports i) (ports j) := by
    intro i j hij
    apply Finset.disjoint_left.mpr
    intro v hvi hvj
    have hne : i.val ≠ j.val := fun h => hij (Subtype.ext h)
    exact Set.disjoint_left.mp (R.model.disjoint hne) (hport_mem i hvi) (hport_mem j hvj)
  have hadmissible : AdmissibleFamily ports a s := by
    constructor
    · intro i
      exact (hcard i).trans (hP.1 i.val.val i.val.property)
    · let e : I ↪ P.parts := ⟨Subtype.val, Subtype.val_injective⟩
      have hsub : (Finset.univ.filter fun i : I => 2 ≤ (ports i).card).map e ⊆
          Finset.univ.filter fun p : P.parts => 2 ≤ p.val.card := by
        intro p hp
        obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp hp
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ((Finset.mem_filter.mp hi).2).trans (hcard i)⟩
      have hbound := Finset.card_le_card hsub
      rw [Finset.card_map] at hbound
      have horiginal : (Finset.univ.filter fun p : P.parts => 2 ≤ p.val.card).card ≤ a := by
        rw [Finset.univ_eq_attach]
        rw [Finset.filter_attach (fun p : Finset V => 2 ≤ p.card) P.parts]
        simpa using hP.2
      exact hbound.trans horiginal
  obtain ⟨D⟩ := hB.realises_family hs ports hports_nonempty hports_disjoint hport_subset hadmissible
  have hretained_notB (i : I) {v : V} (hv : v ∈ (Q i).retained) : v ∉ B := by
    obtain ⟨hvC, hvX⟩ := (Q i).retained_subset hv
    have hvA : v ∈ A := R.within i.val hvC
    intro hvB
    exact hvX (Finset.mem_inter.mpr ⟨hvA, hvB⟩)
  have hinactive_notB (p : P.parts) (hp : ¬ (R.model.branch p ∩ X).Nonempty)
      {v : V} (hv : v ∈ R.model.branch p) : v ∉ B := by
    intro hvB
    exact hp ⟨v, hv, Finset.mem_inter.mpr ⟨R.within p hv, hvB⟩⟩
  let branch (p : P.parts) : Set V :=
    if hp : (R.model.branch p ∩ X).Nonempty then
      D.model.branch ⟨p, hp⟩ ∪ (Q ⟨p, hp⟩).retained else R.model.branch p
  have hdecomp (p : P.parts) {v : V} (hv : v ∈ branch p) :
      (∃ i : I, i.val = p ∧ v ∈ D.model.branch i) ∨ (v ∈ R.model.branch p ∧ v ∉ B) := by
    by_cases hp : (R.model.branch p ∩ X).Nonempty
    · simp only [branch, dif_pos hp] at hv
      rcases hv with hv | hv
      · exact Or.inl ⟨⟨p, hp⟩, rfl, hv⟩
      · exact Or.inr ⟨((Q ⟨p, hp⟩).retained_subset hv).1, hretained_notB _ hv⟩
    · have hvC : v ∈ R.model.branch p := by simpa only [branch, dif_neg hp] using hv
      exact Or.inr ⟨hvC, hinactive_notB p hp hvC⟩
  refine ⟨
    { model :=
        { branch := branch
          connected := ?_
          disjoint := ?_
          adjacent := by intro i j h; exact h.elim }
      contains := ?_
      within := ?_ }⟩
  · intro p
    by_cases hp : (R.model.branch p ∩ X).Nonempty
    · have hdef : branch p = D.model.branch ⟨p, hp⟩ ∪ (Q ⟨p, hp⟩).retained := dif_pos hp
      rw [hdef]
      apply BranchPortData.connected_union_of_edge_agreement (Q ⟨p, hp⟩) _ (D.model.connected _)
      · intro q hq
        exact D.contains _ (Finset.mem_image.mpr ⟨q, hq, rfl⟩)
      · intro v hv w hvw
        exact cliqueCompletion_original_of_outside (A ∩ B) ((Q ⟨p, hp⟩).retained_subset hv).2 hvw
    · have hdef : branch p = R.model.branch p := dif_neg hp
      rw [hdef]
      let f : H.induce (R.model.branch p) →g G.induce (R.model.branch p) :=
        { toFun := id
          map_rel' := by
            intro v w hvw
            apply cliqueCompletion_original_of_outside (A ∩ B) _ hvw
            intro hvX
            exact hp ⟨v.val, v.property, hvX⟩ }
      exact (R.model.connected p).map f Function.surjective_id
  · intro p q hpq
    apply Set.disjoint_left.mpr
    intro v hvp hvq
    rcases hdecomp p hvp with ⟨i, hip, hi⟩ | hp
    · rcases hdecomp q hvq with ⟨j, hjq, hj⟩ | hq
      · have hij : i ≠ j := fun h => hpq (hip.symm.trans ((congrArg Subtype.val h).trans hjq))
        exact Set.disjoint_left.mp (D.model.disjoint hij) hi hj
      · exact hq.2 (D.within i hi)
    · rcases hdecomp q hvq with ⟨j, _, hj⟩ | hq
      · exact hp.2 (D.within j hj)
      · exact Set.disjoint_left.mp (R.model.disjoint hpq) hp.1 hq.1
  · intro p v hv
    by_cases hp : (R.model.branch p ∩ X).Nonempty
    · simp only [branch, dif_pos hp]
      by_cases hvX : v ∈ X
      · exact Or.inl (D.contains _ (Finset.mem_image.mpr
          ⟨⟨v, hvX⟩, (Q ⟨p, hp⟩).inside_marks v hv hvX, rfl⟩))
      · exact Or.inr ((Q ⟨p, hp⟩).outside_marks v hv hvX)
    · simpa only [branch, dif_neg hp] using R.contains p hv
  · intro p v hv
    rcases hdecomp p hv with ⟨i, _, hi⟩ | hp
    · exact Finset.mem_union.mpr (Or.inr (D.within i hi))
    · exact Finset.mem_union.mpr (Or.inl (R.within p hp.1))

/-- The completion observation in its contained-realisation form. The subtype
interpretation of its two goodness hypotheses is provided separately. -/
theorem completion_observation (A B S : Finset V) {a s : ℕ} (hs : 1 ≤ s)
    (hB : GoodWithin G (B : Set V) (A ∩ B) a s)
    (hA : GoodWithin (cliqueCompletion G (A ∩ B)) (A : Set V) S a s) :
    GoodWithin G ((A ∪ B : Finset V) : Set V) S a s := by
  intro P hP
  obtain ⟨R⟩ := hA P hP
  exact transfer_completed_realisation A B S hs hB P hP R

/-- The completion observation with the paper's literal induced-graph hypotheses.
The completed source graph is induced on A, and the destination graph on B. -/
theorem completion_observation_induced (A B S : Finset V)
    (hSA : S ⊆ A) {a s : ℕ} (hs : 1 ≤ s)
    (hB : Good (G.induce (B : Set V))
      ((A ∩ B).subtype (fun v => v ∈ (B : Set V))) a s)
    (hA : Good ((cliqueCompletion G (A ∩ B)).induce (A : Set V))
      (S.subtype (fun v => v ∈ (A : Set V))) a s) : Good G S a s := by
  have hB' : GoodWithin G (B : Set V) (A ∩ B) a s :=
    goodWithin_of_induced (A ∩ B) (fun _ h => (Finset.mem_inter.mp h).2) hs hB
  have hA' : GoodWithin (cliqueCompletion G (A ∩ B)) (A : Set V) S a s :=
    goodWithin_of_induced S hSA hs hA
  exact (completion_observation A B S hs hB' hA').good

end HadwigerConstant.Knitting
