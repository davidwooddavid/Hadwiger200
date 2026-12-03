import HadwigerConstant.Graph.JunctionStars
import HadwigerConstant.Combinatorics.StarParts
import HadwigerConstant.Combinatorics.SingletonPairing

/-!
# Preparing the junction-star endpoint pairs

This file constructs the finite data required by Lemma `root:junctionstars`
(10.4), following its singleton pairing and greedy star-neighbour choices.
The exact total endpoint budget is proved from the original part sizes.
-/

set_option autoImplicit false

namespace HadwigerConstant.Graph.JunctionPreparation

open JunctionStarParts

universe u v
variable {V : Type u} {I : Type v} [Fintype I] [DecidableEq V] {G : SimpleGraph V}

/-- The actual centres, singleton pairing and greedily selected
neighbours in the proof of Lemma10.4. These are construction data, not
an assumed terminal realisation. -/
structure Prepared (G : SimpleGraph V) (groups : I → Finset V) where
  centers : Centers groups
  extra : V
  extra_outside : extra ∉ terminalVertices groups
  pairing : JunctionSingletons.Pairing centers.singletonVertices extra
  ports : centers.DemandIndex → V
  ports_injective : Function.Injective ports
  ports_adjacent : ∀ d, G.Adj (centers.center d.1.val) (ports d)
  ports_outside : ∀ d, ports d ∉ terminalVertices groups ∪
    if centers.singletonVertices.card % 2 = 0 then ∅ else {extra}

/-- Construct the singleton protection and all additional neighbours
under exactly the linked-star degree and pair-budget hypotheses.
The odd-case extra vertex and every greedily chosen neighbour are actual
vertices supplied by the proved cardinal and degree inequalities. -/
theorem exists_prepared [Fintype V] [DecidableRel G.Adj]
    (groups : I → Finset V) (hne : ∀ i, (groups i).Nonempty)
    (hd : Pairwise fun i j => Disjoint (groups i) (groups j))
    (j : ℕ) (hj : 1 ≤ j) (hdegree : 2 * j ≤ G.minDegree)
    (hbudget : JunctionStarCounts.pairBudget (fun i => (groups i).card) ≤ j) :
    Nonempty (Prepared G groups) := by
  classical
  obtain ⟨S⟩ := exists_centers groups hne
  let size (i : I) := (groups i).card
  have hbudget' : JunctionStarCounts.pairBudget size ≤ j := hbudget
  have hN : (terminalVertices groups).card = JunctionStarCounts.terminals size :=
    card_terminalVertices groups hd
  have hQ : S.singletonVertices.card = JunctionStarCounts.singletons size :=
    S.card_singletonVertices hd
  have hP : Fintype.card S.DemandIndex = JunctionStarCounts.extraNeighbours size :=
    S.card_DemandIndex
  have horder := card_gt_twice_of_minDegree j hj hdegree
  have hterm := JunctionStarCounts.terminals_le_twice_pairBudget size S.size_pos
  have hsmall : (terminalVertices groups).card < Fintype.card V := by
    rw [hN]
    omega
  have hextra : ∃ x : V, x ∉ terminalVertices groups := by
    by_contra h
    push Not at h
    have heq : terminalVertices groups = Finset.univ := by ext x; simp [h x]
    have hcard := congrArg Finset.card heq
    rw [Finset.card_univ] at hcard
    omega
  obtain ⟨extra, hextra⟩ := hextra
  have heQ : extra ∉ S.singletonVertices := fun h => hextra (S.singletonVertices_subset h)
  obtain ⟨pairing⟩ := JunctionSingletons.exists_pairing S.singletonVertices extra heQ
  let D : Finset V := terminalVertices groups ∪
    if S.singletonVertices.card % 2 = 0 then ∅ else {extra}
  have hD : D.card = JunctionStarCounts.terminals size + JunctionStarCounts.singletons size % 2 := by
    by_cases heven : JunctionStarCounts.singletons size % 2 = 0
    · simp only [D, hQ, if_pos heven, Finset.union_empty]
      rw [hN, heven, Nat.add_zero]
    · have hmod : JunctionStarCounts.singletons size % 2 = 1 := by
        have hlt := Nat.mod_lt (JunctionStarCounts.singletons size) (by omega : 0 < 2)
        omega
      calc
        D.card = (terminalVertices groups ∪ {extra}).card := by simp only [D, hQ, if_neg heven]
        _ = (terminalVertices groups).card + 1 := by simp [Finset.union_comm, hextra]
        _ = JunctionStarCounts.terminals size + JunctionStarCounts.singletons size % 2 := by
          rw [hN, hmod]
  have hports_budget : D.card + Fintype.card S.DemandIndex ≤ 2 * j := by
    rw [hD, hP]
    have hcount := JunctionStarCounts.exact_endpoint_count size S.size_pos
    omega
  have hports_degree (d : S.DemandIndex) : 2 * j ≤ G.degree (S.center d.1.val) :=
    hdegree.trans (G.minDegree_le_degree _)
  obtain ⟨ports, hinj, hports⟩ := distinct_neighbours_avoiding
    (fun d : S.DemandIndex => S.center d.1.val) D (2 * j) hports_degree hports_budget
  exact ⟨
    { centers := S
      extra := extra
      extra_outside := hextra
      pairing := pairing
      ports := ports
      ports_injective := hinj
      ports_adjacent := fun d => (hports d).1
      ports_outside := fun d => (hports d).2 }⟩

namespace Prepared

variable {groups : I → Finset V} (P : Prepared G groups)

/-- The pairing index of the first leaf, whose other end is the centre. -/
def firstPair (i : Large groups) : P.centers.PairIndex := ⟨i, P.centers.firstLeaf i⟩

/-- A neighbour demand retains its terminal as a non-singleton pair end. -/
def demandPair (d : P.centers.DemandIndex) : P.centers.PairIndex :=
  ⟨d.1, ⟨d.2.val, (Finset.mem_erase.mp d.2.property).2⟩⟩

/-- Starts of the non-singleton pairs in Lemma10.4. The first leaf uses
the centre. Every other leaf uses its separately selected neighbour. -/
def start (e : P.centers.PairIndex) : V :=
  if h : e.2.val = (P.centers.firstLeaf e.1).val then P.centers.center e.1.val
    else P.ports ⟨e.1, ⟨e.2.val, Finset.mem_erase.mpr ⟨h, e.2.property⟩⟩⟩

/-- The other end of a non-singleton pair is its original leaf terminal. -/
def finish (e : P.centers.PairIndex) : V := e.2.val

/-- Each chosen centre is one of the original forbidden terminals. -/
theorem center_mem_terminals (i : I) : P.centers.center i ∈ terminalVertices groups :=
  Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, P.centers.center_mem i⟩

/-- Each non-centre leaf is an original terminal of its part. -/
theorem finish_mem_part (e : P.centers.PairIndex) : P.finish e ∈ groups e.1.val :=
  (Finset.mem_erase.mp e.2.property).2

/-- Leaf ends of different non-singleton pairs are distinct, using
the original partition disjointness in Lemma10.4. -/
theorem finish_injective (hd : Pairwise fun i j => Disjoint (groups i) (groups j)) :
    Function.Injective P.finish := by
  rintro ⟨i, a⟩ ⟨j, b⟩ heq
  have hidx : i.val = j.val := by
    by_contra hne
    exact Finset.disjoint_left.mp (hd hne) (P.finish_mem_part ⟨i, a⟩)
      (heq.symm ▸ P.finish_mem_part ⟨j, b⟩)
  have hij : i = j := Subtype.ext hidx
  subst j
  have hab : a = b := Subtype.ext heq
  subst b
  rfl

/-- Starts of different non-singleton pairs are distinct. Centres are
original terminals and selected neighbours avoid every such terminal. -/
theorem start_injective (hd : Pairwise fun i j => Disjoint (groups i) (groups j)) :
    Function.Injective P.start := by
  rintro ⟨i, a⟩ ⟨j, b⟩ heq
  by_cases ha : a.val = (P.centers.firstLeaf i).val
  · by_cases hb : b.val = (P.centers.firstLeaf j).val
    · have hc : P.centers.center i.val = P.centers.center j.val := by
        simpa only [start, dif_pos ha, dif_pos hb] using heq
      have hij : i = j := Subtype.ext ((P.centers.center_injective hd) hc)
      subst j
      have hab : a = b := Subtype.ext (ha.trans hb.symm)
      subst b
      rfl
    · let d : P.centers.DemandIndex := ⟨j, ⟨b.val, Finset.mem_erase.mpr ⟨hb, b.property⟩⟩⟩
      have hc : P.centers.center i.val = P.ports d := by
        simpa only [start, dif_pos ha, dif_neg hb] using heq
      exact (P.ports_outside d (Finset.mem_union_left _ (hc ▸ P.center_mem_terminals i.val))).elim
  · by_cases hb : b.val = (P.centers.firstLeaf j).val
    · let d : P.centers.DemandIndex := ⟨i, ⟨a.val, Finset.mem_erase.mpr ⟨ha, a.property⟩⟩⟩
      have hc : P.centers.center j.val = P.ports d := by
        simpa only [start, dif_neg ha, dif_pos hb] using heq.symm
      exact (P.ports_outside d (Finset.mem_union_left _ (hc ▸ P.center_mem_terminals j.val))).elim
    · let da : P.centers.DemandIndex := ⟨i, ⟨a.val, Finset.mem_erase.mpr ⟨ha, a.property⟩⟩⟩
      let db : P.centers.DemandIndex := ⟨j, ⟨b.val, Finset.mem_erase.mpr ⟨hb, b.property⟩⟩⟩
      have hp : P.ports da = P.ports db := by
        simpa only [start, dif_neg ha, dif_neg hb] using heq
      exact congrArg P.demandPair (P.ports_injective hp)

/-- A non-singleton start cannot equal any non-singleton leaf end.
This is the remaining disjoint-end check in the star-pair construction. -/
theorem start_ne_finish (hd : Pairwise fun i j => Disjoint (groups i) (groups j))
    (a b : P.centers.PairIndex) : P.start a ≠ P.finish b := by
  intro heq
  by_cases ha : a.2.val = (P.centers.firstLeaf a.1).val
  · have hc : P.centers.center a.1.val = P.finish b := by
      simpa only [start, dif_pos ha] using heq
    have hidx : a.1.val = b.1.val := by
      by_contra hne
      exact Finset.disjoint_left.mp (hd hne) (P.centers.center_mem a.1.val)
        (hc.symm ▸ P.finish_mem_part b)
    have hbnot := (Finset.mem_erase.mp b.2.property).1
    exact hbnot (hc.symm.trans (congrArg P.centers.center hidx))
  · let d : P.centers.DemandIndex := ⟨a.1, ⟨a.2.val, Finset.mem_erase.mpr ⟨ha, a.2.property⟩⟩⟩
    have hp : P.ports d = P.finish b := by simpa only [start, dif_neg ha] using heq
    have hbU : P.finish b ∈ terminalVertices groups :=
      Finset.mem_biUnion.mpr ⟨b.1.val, Finset.mem_univ _, P.finish_mem_part b⟩
    exact P.ports_outside d (Finset.mem_union_left _ (hp.symm ▸ hbU))

/-- Every singleton-protection end lies in the fixed forbidden set
used by the greedy neighbour selection in Lemma10.4. -/
theorem protected_mem_forbidden
    (e : Fin ((P.centers.singletonVertices.card + 1) / 2)) (b : Bool) :
    P.pairing.ends e b ∈ terminalVertices groups ∪
      if P.centers.singletonVertices.card % 2 = 0 then ∅ else {P.extra} := by
  have hmem : P.pairing.ends e b ∈ P.centers.singletonVertices ∪
      if P.centers.singletonVertices.card % 2 = 0 then ∅ else {P.extra} := by
    rw [← P.pairing.endpoint_image]
    exact Finset.mem_image.mpr ⟨(e, b), Finset.mem_univ _, rfl⟩
  rcases Finset.mem_union.mp hmem with hmem | hmem
  · exact Finset.mem_union_left _ (P.centers.singletonVertices_subset hmem)
  · exact Finset.mem_union_right _ hmem

/-- No protected singleton end or odd-case extra vertex belongs to a
non-singleton terminal part in Lemma10.4. -/
theorem protected_not_mem_large (hd : Pairwise fun i j => Disjoint (groups i) (groups j))
    (e : Fin ((P.centers.singletonVertices.card + 1) / 2)) (b : Bool) (i : Large groups) :
    P.pairing.ends e b ∉ groups i.val := by
  intro hv
  have hmem : P.pairing.ends e b ∈ P.centers.singletonVertices ∪
      if P.centers.singletonVertices.card % 2 = 0 then ∅ else {P.extra} := by
    rw [← P.pairing.endpoint_image]
    exact Finset.mem_image.mpr ⟨(e, b), Finset.mem_univ _, rfl⟩
  rcases Finset.mem_union.mp hmem with hmem | hmem
  · obtain ⟨j, hj, hcenter⟩ := Finset.mem_image.mp hmem
    have hjcard : (groups j).card = 1 := (Finset.mem_filter.mp hj).2
    have hidx : j = i.val := by
      by_contra hne
      exact Finset.disjoint_left.mp (hd hne) (P.centers.center_mem j) (hcenter.symm ▸ hv)
    rw [hidx] at hjcard
    have hi := i.property
    omega
  · by_cases heven : P.centers.singletonVertices.card % 2 = 0
    · simp [heven] at hmem
    · have heq : P.pairing.ends e b = P.extra := by simpa [heven] using hmem
      exact P.extra_outside (heq ▸ Finset.mem_biUnion.mpr ⟨i.val, Finset.mem_univ _, hv⟩)

/-- Non-singleton starts avoid all singleton-protection ends. -/
theorem start_ne_protected (hd : Pairwise fun i j => Disjoint (groups i) (groups j))
    (a : P.centers.PairIndex) (e : Fin ((P.centers.singletonVertices.card + 1) / 2))
    (b : Bool) : P.start a ≠ P.pairing.ends e b := by
  intro heq
  by_cases ha : a.2.val = (P.centers.firstLeaf a.1).val
  · have hc : P.centers.center a.1.val = P.pairing.ends e b := by
      simpa only [start, dif_pos ha] using heq
    exact P.protected_not_mem_large hd e b a.1 (hc ▸ P.centers.center_mem a.1.val)
  · let d : P.centers.DemandIndex := ⟨a.1, ⟨a.2.val, Finset.mem_erase.mpr ⟨ha, a.2.property⟩⟩⟩
    have hp : P.ports d = P.pairing.ends e b := by simpa only [start, dif_neg ha] using heq
    exact P.ports_outside d (hp.symm ▸ P.protected_mem_forbidden e b)

/-- Non-singleton leaf ends avoid all singleton-protection ends. -/
theorem finish_ne_protected (hd : Pairwise fun i j => Disjoint (groups i) (groups j))
    (a : P.centers.PairIndex) (e : Fin ((P.centers.singletonVertices.card + 1) / 2))
    (b : Bool) : P.finish a ≠ P.pairing.ends e b := by
  intro heq
  exact P.protected_not_mem_large hd e b a.1 (heq ▸ P.finish_mem_part a)

/-- The non-singleton endpoint pairs in Lemma10.4. -/
def largeEnds (a : P.centers.PairIndex) : Bool → V
  | false => P.start a
  | true => P.finish a

/-- All ends of the non-singleton pairs are distinct. -/
theorem largeEnds_injective (hd : Pairwise fun i j => Disjoint (groups i) (groups j)) :
    Function.Injective (Function.uncurry P.largeEnds) := by
  rintro ⟨a, b⟩ ⟨c, d⟩ heq
  cases b <;> cases d
  · have h : a = c := P.start_injective hd heq
    exact Prod.ext h rfl
  · exact (P.start_ne_finish hd a c heq).elim
  · exact (P.start_ne_finish hd c a heq.symm).elim
  · have h : a = c := P.finish_injective hd heq
    exact Prod.ext h rfl

/-- The full pair index set of Lemma10.4 consists of the non-singleton
pairs and the singleton-protection pairs. -/
abbrev PairIndex := P.centers.PairIndex ⊕ Fin ((P.centers.singletonVertices.card + 1) / 2)

/-- The actual complete endpoint family constructed in Lemma10.4. -/
def ends : P.PairIndex → Bool → V
  | Sum.inl a, b => P.largeEnds a b
  | Sum.inr a, b => P.pairing.ends a b

/-- Every end in the full pair family is distinct, including the ends
that protect singleton groups in Lemma10.4. -/
theorem ends_injective (hd : Pairwise fun i j => Disjoint (groups i) (groups j)) :
    Function.Injective (Function.uncurry P.ends) := by
  rintro ⟨a, b⟩ ⟨c, d⟩ heq
  cases a with
  | inl a =>
      cases c with
      | inl c =>
          have hp : (a, b) = (c, d) := P.largeEnds_injective hd heq
          exact congrArg (fun z : P.centers.PairIndex × Bool => ((Sum.inl z.1 : P.PairIndex), z.2)) hp
      | inr c =>
          cases b
          · exact (P.start_ne_protected hd a c d heq).elim
          · exact (P.finish_ne_protected hd a c d heq).elim
  | inr a =>
      cases c with
      | inl c =>
          cases d
          · exact (P.start_ne_protected hd c a b heq.symm).elim
          · exact (P.finish_ne_protected hd c a b heq.symm).elim
      | inr c =>
          have hp : (a, b) = (c, d) := P.pairing.injective heq
          exact congrArg (fun z : Fin ((P.centers.singletonVertices.card + 1) / 2) × Bool =>
            ((Sum.inr z.1 : P.PairIndex), z.2)) hp

/-- Exact pair count `k=N-g+ceil(g1/2)` of the actual endpoint family. -/
theorem card_PairIndex (hd : Pairwise fun i j => Disjoint (groups i) (groups j)) :
    Fintype.card P.PairIndex = JunctionStarCounts.pairBudget (fun i => (groups i).card) := by
  simp only [PairIndex, Fintype.card_sum, Fintype.card_fin]
  rw [P.centers.card_PairIndex, P.centers.card_singletonVertices hd]
  rfl

/-- Pair ownership in Lemma10.4. Protection pairs have no owner because
their path interiors are discarded after the linkage is found. -/
def owner : P.PairIndex → Option I
  | Sum.inl a => some a.1.val
  | Sum.inr _ => none

/-- Convert the actually prepared vertices and their proved endpoint
properties into the star scheme for Lemma10.4. No scheme existence or
terminal realisation is assumed as an input. -/
def toScheme (hd : Pairwise fun i j => Disjoint (groups i) (groups j)) :
    JunctionStarScheme G groups P.PairIndex := by
  refine
    { ends := P.ends
      ends_injective := P.ends_injective hd
      owner := P.owner
      center := P.centers.center
      center_mem := P.centers.center_mem
      center_end := ?_
      start_adjacent := ?_
      terminal_end := ?_
      singleton_end := ?_ }
  · intro x hx
    let i : Large groups := ⟨x, hx⟩
    refine ⟨Sum.inl (P.firstPair i), rfl, ?_⟩
    simp [ends, largeEnds, firstPair, start, i]
  · intro e i he
    cases e with
    | inl a =>
        have hpart : a.1.val = i := Option.some.inj he
        by_cases ha : a.2.val = (P.centers.firstLeaf a.1).val
        · left
          simpa only [ends, largeEnds, start, dif_pos ha] using congrArg P.centers.center hpart
        · right
          let d : P.centers.DemandIndex :=
            ⟨a.1, ⟨a.2.val, Finset.mem_erase.mpr ⟨ha, a.2.property⟩⟩⟩
          change G.Adj (P.centers.center i) (P.start a)
          have hstart : P.start a = P.ports d := dif_neg ha
          rw [hstart, ← hpart]
          exact P.ports_adjacent d
    | inr a => simp [owner] at he
  · intro i hi x hx
    by_cases hxc : x = P.centers.center i
    · exact Or.inl hxc
    · right
      let ii : Large groups := ⟨i, hi⟩
      let e : P.centers.PairIndex := ⟨ii, ⟨x, Finset.mem_erase.mpr ⟨hxc, hx⟩⟩⟩
      exact ⟨Sum.inl e, rfl, rfl⟩
  · intro i hi x hx
    have hxQ := P.centers.mem_singletonVertices i hi x hx
    have hmem : x ∈ Finset.univ.image (Function.uncurry P.pairing.ends) := by
      rw [P.pairing.endpoint_image]
      exact Finset.mem_union_left _ hxQ
    obtain ⟨⟨e, b⟩, _, hend⟩ := Finset.mem_image.mp hmem
    exact ⟨Sum.inr e, b, hend, rfl⟩

end Prepared

/-- Lemma `root:junctionstars` (10.4), with the actual finite terminal
partition represented by its indexed disjoint nonempty parts. The
budget is exactly `N-g+ceil(g1/2)`, computed from those part sizes.
The proof constructs the star neighbours and all endpoint pairs, pads
the linkage if needed, and proves the connected disjoint realisation. -/
theorem junction_stars [Fintype V] [DecidableRel G.Adj]
    (groups : I → Finset V) (hne : ∀ i, (groups i).Nonempty)
    (hd : Pairwise fun i j => Disjoint (groups i) (groups j))
    (j : ℕ) (hj : 1 ≤ j) (hlinked : Linked G j) (hdegree : 2 * j ≤ G.minDegree)
    (hbudget : JunctionStarCounts.pairBudget (fun i => (groups i).card) ≤ j) :
    Nonempty (Knitting.TerminalRealisation G groups) := by
  obtain ⟨P⟩ := exists_prepared groups hne hd j hj hdegree hbudget
  have hcount : Fintype.card P.PairIndex ≤ j := by
    rw [P.card_PairIndex hd]
    exact hbudget
  exact (P.toScheme hd).realisable_of_linked hlinked hcount hne hd

end HadwigerConstant.Graph.JunctionPreparation
