import HadwigerConstant.Graph.Groups

/-!
# Retaining marked outside components

This file follows Lemma `root:groupports` (10.6). A marked outside
component is retained in its entirety and is attached to a realising set
inside the piece by a chosen port. Group-wovenness is an explicit input.
-/

set_option autoImplicit false

namespace HadwigerConstant.Graph

universe u
variable {V : Type u} {G : SimpleGraph V}

/-- The ambient vertices of a component in an induced subgraph, as used
for the outside components in Lemma `root:groupports`. -/
def componentVertices {S : Set V} (K : (G.induce S).ConnectedComponent) : Set V :=
  Subtype.val '' K.supp

/-- An outside component contains only vertices of its defining set. -/
theorem componentVertices_subset {S : Set V} (K : (G.induce S).ConnectedComponent) :
    componentVertices K ⊆ S := by
  rintro v ⟨x, _, rfl⟩
  exact x.property

/-- Lift connectedness from a subtype to its ambient vertex set. This
keeps the whole component in the proof of Lemma `root:groupports`. -/
theorem connected_induce_subtype_image {S : Set V} {T : Set S}
    (h : ((G.induce S).induce T).Connected) :
    (G.induce (Subtype.val '' T)).Connected := by
  let f : ((G.induce S).induce T) →g G.induce (Subtype.val '' T) :=
    { toFun := fun x => ⟨x.val.val, ⟨x.val, x.property, rfl⟩⟩
      map_rel' := fun h => h }
  apply h.map f
  rintro ⟨v, x, hx, rfl⟩
  exact ⟨⟨x, hx⟩, rfl⟩

/-- Every whole outside component used by Lemma `root:groupports` is a
nonempty connected ambient vertex set. -/
theorem connected_componentVertices {S : Set V}
    (K : (G.induce S).ConnectedComponent) : (G.induce (componentVertices K)).Connected :=
  connected_induce_subtype_image K.connected_toSimpleGraph

/-- A component outside a piece has an edge to that piece whenever its
original branch is connected and meets the piece. This supplies the
chosen port in Lemma `root:groupports`. -/
theorem outside_component_has_port (C F : Set V) (hC : (G.induce C).Connected)
    (hmeet : (C ∩ F).Nonempty) (K : (G.induce (C \ F)).ConnectedComponent) :
    ∃ p ∈ C ∩ F, ∃ z ∈ componentVertices K, G.Adj z p := by
  classical
  by_contra hno
  have hwalk : ∀ {a b : C} (p : (G.induce C).Walk a b)
      (ha : a.val ∉ F)
      (haK : (⟨a.val, a.property, ha⟩ : ↥(C \ F)) ∈ K.supp),
      ∃ hb : b.val ∉ F, (⟨b.val, b.property, hb⟩ : ↥(C \ F)) ∈ K.supp := by
    intro a b p
    induction p with
    | nil => intro ha haK; exact ⟨ha, haK⟩
    | @cons a b c hab p ih =>
        intro ha haK
        by_cases hbF : b.val ∈ F
        · exact (hno ⟨b.val, ⟨b.property, hbF⟩, a.val,
            ⟨⟨a.val, a.property, ha⟩, haK, rfl⟩, hab⟩).elim
        · have hedge : (G.induce (C \ F)).Adj
              ⟨a.val, a.property, ha⟩ ⟨b.val, b.property, hbF⟩ := hab
          exact ih hbF ((K.mem_supp_congr_adj hedge).mp haK)
  obtain ⟨x, hx⟩ := K.nonempty_supp
  obtain ⟨y, hyC, hyF⟩ := hmeet
  obtain ⟨p⟩ := hC.preconnected ⟨x.val, x.property.1⟩ ⟨y, hyC⟩
  obtain ⟨hyNotF, _⟩ := hwalk p x.property.2 hx
  exact hyNotF hyF

section FiniteMarks

variable [DecidableEq V]

/-- The local port construction in Lemma `root:groupports`, before
group-wovenness is used. The retained set contains whole marked outside
components, and every retained vertex lies in a connected component
attached by an edge to one of the terminals. -/
structure BranchPortData (G : SimpleGraph V) (C F : Set V) (S : Finset V) where
  terminals : Finset F
  retained : Set V
  nonempty : terminals.Nonempty
  card_le : terminals.card ≤ max 1 S.card
  terminals_in_branch : ∀ p ∈ terminals, p.val ∈ C
  inside_marks : ∀ s ∈ S, ∀ hs : s ∈ F, (⟨s, hs⟩ : F) ∈ terminals
  outside_marks : ∀ s ∈ S, s ∉ F → s ∈ retained
  retained_subset : retained ⊆ C \ F
  retains_component : ∀ K : (G.induce (C \ F)).ConnectedComponent,
    (∃ s ∈ S, ∃ hs : s ∈ C \ F, (⟨s, hs⟩ : ↥(C \ F)) ∈ K.supp) →
    componentVertices K ⊆ retained
  attached : ∀ v ∈ retained, ∃ T ⊆ retained,
    (G.induce T).Connected ∧ v ∈ T ∧
    ∃ z ∈ T, ∃ p ∈ terminals, G.Adj z p.val

/-- Choose one port per outside component and add the marks inside the
piece, as in Lemma `root:groupports`. With no marks, choose one vertex
of the nonempty intersection instead. -/
theorem exists_branchPortData (C F : Set V) (S : Finset V)
    (hC : (G.induce C).Connected) (hmeet : (C ∩ F).Nonempty)
    (hSC : (S : Set V) ⊆ C) : Nonempty (BranchPortData G C F S) := by
  classical
  by_cases hempty : S = ∅
  · subst S
    obtain ⟨p, hpC, hpF⟩ := hmeet
    refine ⟨
      { terminals := {⟨p, hpF⟩}
        retained := ∅
        nonempty := Finset.singleton_nonempty _
        card_le := by simp
        terminals_in_branch := ?_
        inside_marks := by simp
        outside_marks := by simp
        retained_subset := Set.empty_subset _
        retains_component := by simp
        attached := by simp }⟩
    intro q hq
    have hqeq : q = ⟨p, hpF⟩ := Finset.mem_singleton.mp hq
    subst q
    exact hpC
  · let O := S.filter fun v => v ∉ F
    let k : O → (G.induce (C \ F)).ConnectedComponent := fun s =>
      (G.induce (C \ F)).connectedComponentMk
        ⟨s.val, hSC (Finset.mem_filter.mp s.property).1,
          (Finset.mem_filter.mp s.property).2⟩
    have hpExists (K : (G.induce (C \ F)).ConnectedComponent) :
        ∃ p : F, p.val ∈ C ∧ ∃ z ∈ componentVertices K, G.Adj z p.val := by
      obtain ⟨p, hp, z, hz, hadj⟩ := outside_component_has_port C F hC hmeet K
      exact ⟨⟨p, hp.2⟩, hp.1, z, hz, hadj⟩
    choose port hport using hpExists
    let Uout : Finset F := O.attach.image fun s => port (k s)
    let Uin : Finset F := S.subtype fun v => v ∈ F
    let U := Uout ∪ Uin
    let R : Set V := {v | ∃ s : O, v ∈ componentVertices (k s)}
    have hport_mem (s : O) : port (k s) ∈ U := by
      apply Finset.mem_union_left
      exact Finset.mem_image.mpr ⟨s, Finset.mem_attach _ _, rfl⟩
    have hin_mem (s : V) (hs : s ∈ S) (hsF : s ∈ F) : (⟨s, hsF⟩ : F) ∈ U := by
      apply Finset.mem_union_right
      exact Finset.mem_subtype.mpr hs
    have hU_nonempty : U.Nonempty := by
      obtain ⟨s, hs⟩ := Finset.nonempty_iff_ne_empty.mpr hempty
      by_cases hsF : s ∈ F
      · exact ⟨⟨s, hsF⟩, hin_mem s hs hsF⟩
      · let os : O := ⟨s, Finset.mem_filter.mpr ⟨hs, hsF⟩⟩
        exact ⟨port (k os), hport_mem os⟩
    have hU_card : U.card ≤ S.card := by
      have ho : Uout.card ≤ O.card := (Finset.card_image_le).trans_eq Finset.card_attach
      have hi : Uin.card = (S.filter fun v => v ∈ F).card := Finset.card_subtype _ _
      have hsplit := Finset.card_filter_add_card_filter_not (s := S) (p := fun v => v ∈ F)
      have hu := Finset.card_union_le Uout Uin
      dsimp [U]
      dsimp [O] at ho
      omega
    refine ⟨
      { terminals := U
        retained := R
        nonempty := hU_nonempty
        card_le := hU_card.trans (le_max_right _ _)
        terminals_in_branch := ?_
        inside_marks := hin_mem
        outside_marks := ?_
        retained_subset := ?_
        retains_component := ?_
        attached := ?_ }⟩
    · intro p hp
      rcases Finset.mem_union.mp hp with hp | hp
      · obtain ⟨s, _, rfl⟩ := Finset.mem_image.mp hp
        exact (hport (k s)).1
      · exact hSC (Finset.mem_subtype.mp hp)
    · intro s hs hsF
      let os : O := ⟨s, Finset.mem_filter.mpr ⟨hs, hsF⟩⟩
      refine ⟨os, ?_⟩
      exact ⟨⟨s, hSC hs, hsF⟩, rfl, rfl⟩
    · rintro v ⟨s, hv⟩
      exact componentVertices_subset (k s) hv
    · intro K hK v hv
      obtain ⟨s, hs, hsout, hsK⟩ := hK
      let os : O := ⟨s, Finset.mem_filter.mpr ⟨hs, hsout.2⟩⟩
      have hk : k os = K := hsK
      exact ⟨os, hk.symm ▸ hv⟩
    · rintro v ⟨s, hv⟩
      obtain ⟨z, hz, hadj⟩ := (hport (k s)).2
      exact ⟨componentVertices (k s), (fun _ hx => ⟨s, hx⟩),
        connected_componentVertices (k s), hv, z, hz, port (k s), hport_mem s, hadj⟩

/-- Select the proved local port data of Lemma `root:groupports`. -/
noncomputable def branchPortData (C F : Set V) (S : Finset V)
    (hC : (G.induce C).Connected) (hmeet : (C ∩ F).Nonempty)
    (hSC : (S : Set V) ⊆ C) : BranchPortData G C F S :=
  Classical.choice (exists_branchPortData C F S hC hmeet hSC)

omit [DecidableEq V] in
/-- Adding whole connected patches, each with an edge to a connected
base, preserves connectedness. This is the final reattachment operation
in Lemma `root:groupports`. -/
theorem connected_with_attached_sets (D R : Set V) (hD : (G.induce D).Connected)
    (hattach : ∀ v ∈ R, ∃ T ⊆ R, (G.induce T).Connected ∧ v ∈ T ∧
      ∃ z ∈ T, ∃ p ∈ D, G.Adj z p) : (G.induce (D ∪ R)).Connected := by
  obtain ⟨c, hc⟩ := hD.nonempty
  apply G.induce_connected_of_patches c (Or.inl hc)
  intro v hv
  rcases hv with hv | hv
  · exact ⟨D, Set.subset_union_left, hc, hv, hD.preconnected ⟨c, hc⟩ ⟨v, hv⟩⟩
  · obtain ⟨T, hTR, hT, hvT, z, hz, p, hp, hzp⟩ := hattach v hv
    have hDT := SimpleGraph.connected_induce_union hD.preconnected hT.preconnected hp hz hzp.symm
    exact ⟨D ∪ T, Set.union_subset Set.subset_union_left
      (hTR.trans Set.subset_union_right), Or.inl hc, Or.inr hvT,
      hDT.preconnected ⟨c, Or.inl hc⟩ ⟨v, Or.inr hvT⟩⟩

omit [DecidableEq V] in
/-- Reattaching the retained components to any connected set containing
their ports proves the connectedness claimed in Lemma `root:groupports`. -/
theorem BranchPortData.connected_union {C F : Set V} {S : Finset V}
    (P : BranchPortData G C F S) (D : Set V) (hD : (G.induce D).Connected)
    (hcontains : ∀ p ∈ P.terminals, p.val ∈ D) :
    (G.induce (D ∪ P.retained)).Connected := by
  apply connected_with_attached_sets D P.retained hD
  intro v hv
  obtain ⟨T, hTR, hT, hvT, z, hz, p, hp, hadj⟩ := P.attached v hv
  exact ⟨T, hTR, hT, hvT, z, hz, p.val, hcontains p hp, hadj⟩

/-- The complete output of Lemma `root:groupports`, including retention
of each whole marked outside component and unchanged branches that
avoid the piece. Connectedness always includes nonemptiness. -/
structure MarkedGroupRerouting {n : ℕ} (G : SimpleGraph V) (F : Set V)
    (C : Fin n → Set V) (S : Fin n → Finset V) (A : Finset (Fin n)) where
  branch : Fin n → Set V
  connected : ∀ x, (G.induce (branch x)).Connected
  disjoint : Pairwise fun x y => Disjoint (branch x) (branch y)
  marks : ∀ x, (S x : Set V) ⊆ branch x
  outside_subset : ∀ x, branch x \ F ⊆ C x \ F
  retains_component : ∀ x (K : (G.induce (C x \ F)).ConnectedComponent),
    (∃ s ∈ S x, ∃ hs : s ∈ C x \ F, (⟨s, hs⟩ : ↥(C x \ F)) ∈ K.supp) →
    componentVertices K ⊆ branch x
  designated_connected : ∀ x ∈ A, (G.induce (branch x ∩ F)).Connected
  designated_adjacent : ∀ x ∈ A, ∀ y ∈ A, x ≠ y →
    ∃ v ∈ branch x ∩ F, ∃ w ∈ branch y ∩ F, G.Adj v w
  unchanged : ∀ x, Disjoint (C x) F → branch x = C x

omit [DecidableEq V] in
/-- The explicit nonempty-intersection clause of Lemma
`root:groupports`(iv), extracted from connectedness of the local branch. -/
theorem MarkedGroupRerouting.designated_nonempty {n : ℕ} {F : Set V}
    {C : Fin n → Set V} {S : Fin n → Finset V} {A : Finset (Fin n)}
    (R : MarkedGroupRerouting G F C S A) (x : Fin n) (hx : x ∈ A) :
    (R.branch x ∩ F).Nonempty := by
  obtain ⟨v⟩ := (R.designated_connected x hx).nonempty
  exact ⟨v.val, v.property⟩

omit [DecidableEq V] in
/-- The explicit containment of marks inside the piece in Lemma
`root:groupports`(iv), as a consequence of retaining every mark. -/
theorem MarkedGroupRerouting.inside_marks {n : ℕ} {F : Set V}
    {C : Fin n → Set V} {S : Fin n → Finset V} {A : Finset (Fin n)}
    (R : MarkedGroupRerouting G F C S A) (x : Fin n) :
    (S x : Set V) ∩ F ⊆ R.branch x ∩ F :=
  fun _ hs => ⟨R.marks x hs.1, hs.2⟩

/-- Lemma `root:groupports` (10.6). Retain marked outside components,
choose their ports, realise at most `4n-a` terminals using the assumed
group-wovenness of the induced piece, and reattach the whole components. -/
theorem group_ports {n : ℕ} (_hn : 1 ≤ n) (F : Set V) (C : Fin n → Set V)
    (hC : ∀ x, (G.induce (C x)).Connected)
    (hdisjoint : Pairwise fun x y => Disjoint (C x) (C y))
    (A : Finset (Fin n)) (_hA : A.Nonempty)
    (hAmeet : ∀ x ∈ A, (C x ∩ F).Nonempty)
    (S : Fin n → Finset V) (hSC : ∀ x, (S x : Set V) ⊆ C x)
    (hmarkA : ∀ x ∈ A, (S x).card ≤ 3)
    (hmarkOther : ∀ x ∉ A, 1 ≤ (S x).card ∧ (S x).card ≤ 4)
    (hW : GroupWoven (G.induce F) A.card (4 * n - A.card)) :
    Nonempty (MarkedGroupRerouting G F C S A) := by
  classical
  let I : Type := {x : Fin n // (C x ∩ F).Nonempty}
  letI : Fintype I := Fintype.ofFinite _
  letI : DecidableEq I := Classical.decEq _
  let P (i : I) : BranchPortData G (C i.val) F (S i.val) :=
    branchPortData (C i.val) F (S i.val) (hC i.val) i.property (hSC i.val)
  have hsize (x : Fin n) : (S x).card ≤ 4 := by
    by_cases hx : x ∈ A
    · have h := hmarkA x hx
      omega
    · exact (hmarkOther x hx).2
  let T : TerminalGroups F I :=
    { terminals := fun i => (P i).terminals
      nonempty := fun i => (P i).nonempty
      disjoint := by
        intro i j hij
        apply Finset.disjoint_left.mpr
        intro p hpi hpj
        have hne : i.val ≠ j.val := fun h => hij (Subtype.ext h)
        exact Set.disjoint_left.mp (hdisjoint hne)
          ((P i).terminals_in_branch p hpi) ((P j).terminals_in_branch p hpj)
      size_le_four := by
        intro i
        have h := (P i).card_le
        have hs := hsize i.val
        omega }
  let A' : Finset I := A.subtype fun x => (C x ∩ F).Nonempty
  have hAcard : A'.card = A.card := by
    dsimp [A']
    rw [Finset.card_subtype, Finset.filter_eq_self.mpr hAmeet]
  have hthree : ∀ i ∈ A', (T.terminals i).card ≤ 3 := by
    intro i hi
    have hiA : i.val ∈ A := Finset.mem_subtype.mp hi
    have h := (P i).card_le
    have hs := hmarkA i.val hiA
    change (P i).terminals.card ≤ 3
    omega
  have hindices : Fintype.card I ≤ n := by
    simpa using Fintype.card_le_of_injective (fun i : I => i.val) Subtype.val_injective
  have hbudget : T.terminalCount ≤ 4 * n - A.card := by
    rw [← hAcard]
    exact T.terminalCount_le_four_sub A' hthree n hindices
  obtain ⟨D⟩ := hW I T A' hAcard hbudget
  let inside (i : I) : Set V := Subtype.val '' D.branch i
  have hinF (i : I) : inside i ⊆ F := by rintro v ⟨p, _, rfl⟩; exact p.property
  have hinConnected (i : I) : (G.induce (inside i)).Connected :=
    connected_induce_subtype_image (D.connected i)
  have hterminal (i : I) (p : F) (hp : p ∈ (P i).terminals) : p.val ∈ inside i :=
    ⟨p, D.contains i hp, rfl⟩
  have hinDisjoint : Pairwise fun i j => Disjoint (inside i) (inside j) := by
    intro i j hij
    apply Set.disjoint_left.mpr
    rintro v ⟨p, hp, rfl⟩ ⟨q, hq, hqp⟩
    have hqeq : q = p := Subtype.ext hqp
    subst q
    exact Set.disjoint_left.mp (D.disjoint hij) hp hq
  let C' (x : Fin n) : Set V :=
    if hx : (C x ∩ F).Nonempty then inside ⟨x, hx⟩ ∪ (P ⟨x, hx⟩).retained else C x
  have hdecomp (x : Fin n) (v : V) (hv : v ∈ C' x) :
      (∃ i : I, i.val = x ∧ v ∈ inside i) ∨ (v ∈ C x ∧ v ∉ F) := by
    by_cases hx : (C x ∩ F).Nonempty
    · simp only [C', dif_pos hx] at hv
      rcases hv with hv | hv
      · exact Or.inl ⟨⟨x, hx⟩, rfl, hv⟩
      · exact Or.inr ((P ⟨x, hx⟩).retained_subset hv)
    · have hvC : v ∈ C x := by simpa only [C', dif_neg hx] using hv
      exact Or.inr ⟨hvC, fun hvF => hx ⟨v, hvC, hvF⟩⟩
  have hcap (x : Fin n) (hx : (C x ∩ F).Nonempty) :
      C' x ∩ F = inside ⟨x, hx⟩ := by
    ext v
    simp only [C', dif_pos hx, Set.mem_inter_iff, Set.mem_union]
    constructor
    · rintro ⟨hv | hv, hvF⟩
      · exact hv
      · exact ((P ⟨x, hx⟩).retained_subset hv).2 hvF |>.elim
    · intro hv
      exact ⟨Or.inl hv, hinF ⟨x, hx⟩ hv⟩
  refine ⟨
    { branch := C'
      connected := ?_
      disjoint := ?_
      marks := ?_
      outside_subset := ?_
      retains_component := ?_
      designated_connected := ?_
      designated_adjacent := ?_
      unchanged := ?_ }⟩
  · intro x
    by_cases hx : (C x ∩ F).Nonempty
    · have hdef : C' x = inside ⟨x, hx⟩ ∪ (P ⟨x, hx⟩).retained := dif_pos hx
      rw [hdef]
      exact (P ⟨x, hx⟩).connected_union _ (hinConnected _) (hterminal _)
    · have hdef : C' x = C x := dif_neg hx
      rw [hdef]
      exact hC x
  · intro x y hxy
    apply Set.disjoint_left.mpr
    intro v hvx hvy
    rcases hdecomp x v hvx with ⟨i, hix, hi⟩ | hx
    · rcases hdecomp y v hvy with ⟨j, hjy, hj⟩ | hy
      · have hij : i ≠ j := fun h => hxy
          (hix.symm.trans ((congrArg Subtype.val h).trans hjy))
        exact Set.disjoint_left.mp (hinDisjoint hij) hi hj
      · exact hy.2 (hinF i hi)
    · rcases hdecomp y v hvy with ⟨j, _, hj⟩ | hy
      · exact hx.2 (hinF j hj)
      · exact Set.disjoint_left.mp (hdisjoint hxy) hx.1 hy.1
  · intro x s hs
    by_cases hx : (C x ∩ F).Nonempty
    · simp only [C', dif_pos hx]
      by_cases hsF : s ∈ F
      · exact Or.inl (hterminal _ ⟨s, hsF⟩ ((P ⟨x, hx⟩).inside_marks s hs hsF))
      · exact Or.inr ((P ⟨x, hx⟩).outside_marks s hs hsF)
    · simpa only [C', dif_neg hx] using hSC x hs
  · intro x v hv
    rcases hdecomp x v hv.1 with ⟨i, _, hi⟩ | hx
    · exact (hv.2 (hinF i hi)).elim
    · exact hx
  · intro x K hK
    by_cases hx : (C x ∩ F).Nonempty
    · simp only [C', dif_pos hx]
      exact ((P ⟨x, hx⟩).retains_component K hK).trans Set.subset_union_right
    · simpa only [C', dif_neg hx] using
        ((componentVertices_subset K).trans (fun _ hv => hv.1))
  · intro x hxA
    rw [hcap x (hAmeet x hxA)]
    exact hinConnected _
  · intro x hxA y hyA hxy
    let i : I := ⟨x, hAmeet x hxA⟩
    let j : I := ⟨y, hAmeet y hyA⟩
    have hi : i ∈ A' := Finset.mem_subtype.mpr hxA
    have hj : j ∈ A' := Finset.mem_subtype.mpr hyA
    have hij : i ≠ j := fun h => hxy (congrArg Subtype.val h)
    obtain ⟨p, hp, q, hq, hadj⟩ := D.adjacent i hi j hj hij
    refine ⟨p.val, ?_, q.val, ?_, hadj⟩
    · rw [hcap x (hAmeet x hxA)]
      exact ⟨p, hp, rfl⟩
    · rw [hcap y (hAmeet y hyA)]
      exact ⟨q, hq, rfl⟩
  · intro x havoid
    have hx : ¬ (C x ∩ F).Nonempty := by
      rintro ⟨v, hvC, hvF⟩
      exact Set.disjoint_left.mp havoid hvC hvF
    simp only [C', dif_neg hx]

end FiniteMarks

end HadwigerConstant.Graph
