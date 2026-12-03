import HadwigerConstant.Graph.GroupPorts

/-!
# Gluing local group models

This file follows Lemma `root:groupglue` (10.7). Marks have fixed tokens
and variable occupied vertices. Tokens remain distinct when their
occupied vertices coincide, as required by the paper's proof.
-/

set_option autoImplicit false

namespace HadwigerConstant.Graph

universe u v
variable {V : Type u} {G : SimpleGraph V}

/-- A connected local branch lying outside the next piece is contained
in one entire outside component. This is the retention step in the
proof of Lemma `root:groupglue`. -/
theorem connected_set_in_outside_component (C F L : Set V)
    (hL : (G.induce L).Connected) (hLC : L ⊆ C \ F) (s : V) (hs : s ∈ L) :
    ∃ K : (G.induce (C \ F)).ConnectedComponent,
      (⟨s, hLC hs⟩ : ↥(C \ F)) ∈ K.supp ∧ L ⊆ componentVertices K := by
  let K := (G.induce (C \ F)).connectedComponentMk ⟨s, hLC hs⟩
  refine ⟨K, rfl, ?_⟩
  intro z hz
  let f : G.induce L →g G.induce (C \ F) :=
    { toFun := fun x => ⟨x.val, hLC x.property⟩
      map_rel' := fun h => h }
  have hreach := (hL.preconnected ⟨z, hz⟩ ⟨s, hs⟩).map f
  exact ⟨⟨z, hLC hz⟩, SimpleGraph.ConnectedComponent.sound hreach, rfl⟩

/-- A previously installed connected local branch survives a rerouting
when it contains a retained mark and avoids the new piece. This uses
whole-component retention from Lemma `root:groupports`, not just the
survival of a path through that mark. -/
theorem MarkedGroupRerouting.retains_connected_marked_set
    [DecidableEq V] {n : ℕ} {F : Set V} {C : Fin n → Set V}
    {S : Fin n → Finset V} {A : Finset (Fin n)}
    (R : MarkedGroupRerouting G F C S A) (x : Fin n) (L : Set V)
    (hL : (G.induce L).Connected) (hLC : L ⊆ C x) (hLF : Disjoint L F)
    (s : V) (hs : s ∈ S x) (hsL : s ∈ L) : L ⊆ R.branch x := by
  have hLout : L ⊆ C x \ F := fun z hz =>
    ⟨hLC hz, fun hzF => Set.disjoint_left.mp hLF hz hzF⟩
  obtain ⟨K, hsK, hLK⟩ := connected_set_in_outside_component (C x) F L hL hLout s hsL
  exact hLK.trans (R.retains_component x K ⟨s, hs, hLout hsL, hsK⟩)

namespace GroupGlue

variable {Token : Type v} [DecidableEq V]

/-- Occupied vertices are an image of the counted mark tokens in
Lemma `root:groupglue`. Distinct tokens may have equal positions. -/
def occupied (M : Finset Token) (position : Token → V) : Finset V := M.image position

/-- Coincident occupied vertices cannot increase the counted-mark bound
in Lemma `root:groupglue`. -/
theorem card_occupied_le (M : Finset Token) (position : Token → V) :
    (occupied M position).card ≤ M.card := Finset.card_image_le

/-- Any nonempty family of counted marks has a nonempty set of occupied
vertices, even when several marks coincide. -/
theorem occupied_nonempty (M : Finset Token) (position : Token → V) (hM : M.Nonempty) :
    (occupied M position).Nonempty := Finset.image_nonempty.mpr hM

/-- Discarding the current temporary token leaves at most three
occupied marks when the original token budget is four. This remains
valid when permanent occurrence marks and roots occupy the same vertex. -/
theorem card_occupied_erase_le_three [DecidableEq Token] (M : Finset Token) (position : Token → V)
    (hM : M.card ≤ 4) (t : Token) (ht : t ∈ M) :
    (occupied (M.erase t) position).card ≤ 3 := by
  have hcard := Finset.card_erase_add_one ht
  have h := card_occupied_le (M.erase t) position
  omega

/-- The two invariants of Lemma `root:groupglue`, together with the mark
positions needed to run the next step. `processed` indexes all installed
local branches. Marks outside the occurrence-token range are fixed roots. -/
structure State {n p : ℕ} (G : SimpleGraph V) (F : Fin p → Set V)
    (A : Fin p → Finset (Fin n)) (marks : Fin n → Finset Token)
    (occurrence : Fin p → Token) (initial : Fin n → Token → V)
    (processed : Finset (Fin p)) where
  branch : Fin n → Set V
  connected : ∀ x, (G.induce (branch x)).Connected
  disjoint : Pairwise fun x y => Disjoint (branch x) (branch y)
  position : Fin n → Token → V
  marks_in_branch : ∀ x t, t ∈ marks x → position x t ∈ branch x
  unprocessed_position : ∀ i ∉ processed, ∀ x ∈ A i, position x (occurrence i) ∈ F i
  roots_fixed : ∀ x t, t ∈ marks x → (∀ i, occurrence i ≠ t) →
    position x t = initial x t
  localBranch : Fin p → Fin n → Set V
  local_connected : ∀ i ∈ processed, ∀ x ∈ A i, (G.induce (localBranch i x)).Connected
  local_in_piece : ∀ i ∈ processed, ∀ x ∈ A i, localBranch i x ⊆ F i
  local_in_branch : ∀ i ∈ processed, ∀ x ∈ A i, localBranch i x ⊆ branch x
  local_mark : ∀ i ∈ processed, ∀ x ∈ A i, position x (occurrence i) ∈ localBranch i x
  local_adjacent : ∀ i ∈ processed, ∀ x ∈ A i, ∀ y ∈ A i, x ≠ y →
    ∃ z ∈ localBranch i x, ∃ w ∈ localBranch i y, G.Adj z w

/-- Initialise the paper's gluing invariants from the given realisation
of the initial occurrence/root groups. No local branches are installed. -/
def initialState {n p : ℕ} (F : Fin p → Set V) (A : Fin p → Finset (Fin n))
    (marks : Fin n → Finset Token) (occurrence : Fin p → Token)
    (initial : Fin n → Token → V) (C : Fin n → Set V)
    (hC : ∀ x, (G.induce (C x)).Connected)
    (hdisjoint : Pairwise fun x y => Disjoint (C x) (C y))
    (hmarks : ∀ x t, t ∈ marks x → initial x t ∈ C x)
    (hpiece : ∀ i x, x ∈ A i → initial x (occurrence i) ∈ F i) :
    State G F A marks occurrence initial ∅ where
  branch := C
  connected := hC
  disjoint := hdisjoint
  position := initial
  marks_in_branch := hmarks
  unprocessed_position := fun i _ x hx => hpiece i x hx
  roots_fixed := fun _ _ _ _ => rfl
  localBranch := fun _ _ => ∅
  local_connected := by simp
  local_in_piece := by simp
  local_in_branch := by simp
  local_mark := by simp
  local_adjacent := by simp

/-- One processing step of Lemma `root:groupglue`. Only the current
temporary occurrence tokens are removed before applying the port lemma.
Every earlier local branch is retained in its entirety. -/
theorem advance_state [DecidableEq Token] {n p : ℕ} (hn : 1 ≤ n)
    (F : Fin p → Set V) (hF : Pairwise fun i j => Disjoint (F i) (F j))
    (A : Fin p → Finset (Fin n)) (hA : ∀ i, (A i).Nonempty)
    (hW : ∀ i, GroupWoven (G.induce (F i)) (A i).card (4 * n - (A i).card))
    (marks : Fin n → Finset Token) (hmarks : ∀ x, (marks x).Nonempty)
    (hbudget : ∀ x, (marks x).card ≤ 4)
    (occurrence : Fin p → Token) (hinj : Function.Injective occurrence)
    (hocc : ∀ i x, occurrence i ∈ marks x ↔ x ∈ A i)
    (initial : Fin n → Token → V) (processed : Finset (Fin p))
    (st : State G F A marks occurrence initial processed)
    (i : Fin p) (hi : i ∉ processed) :
    Nonempty (State G F A marks occurrence initial (insert i processed)) := by
  classical
  let remaining (x : Fin n) := if x ∈ A i then (marks x).erase (occurrence i) else marks x
  let S (x : Fin n) := occupied (remaining x) (st.position x)
  have hrem (x : Fin n) : remaining x ⊆ marks x := by
    by_cases hx : x ∈ A i
    · simpa only [remaining, if_pos hx] using Finset.erase_subset (occurrence i) (marks x)
    · simp only [remaining, if_neg hx, Finset.Subset.refl]
  have hS : ∀ x, (S x : Set V) ⊆ st.branch x := by
    intro x v hv
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hv
    exact st.marks_in_branch x t (hrem x ht)
  have hthree (x : Fin n) (hx : x ∈ A i) : (S x).card ≤ 3 := by
    simpa only [S, remaining, if_pos hx] using
      card_occupied_erase_le_three (marks x) (st.position x) (hbudget x)
        (occurrence i) ((hocc i x).mpr hx)
  have hfour (x : Fin n) (hx : x ∉ A i) : 1 ≤ (S x).card ∧ (S x).card ≤ 4 := by
    have hnz := Finset.card_pos.mpr (occupied_nonempty (marks x) (st.position x) (hmarks x))
    have hlow : 1 ≤ (occupied (marks x) (st.position x)).card := Nat.succ_le_of_lt hnz
    have hcard := (card_occupied_le (marks x) (st.position x)).trans (hbudget x)
    simpa only [S, remaining, if_neg hx] using And.intro hlow hcard
  have hmeet (x : Fin n) (hx : x ∈ A i) : (st.branch x ∩ F i).Nonempty :=
    ⟨st.position x (occurrence i),
      st.marks_in_branch x _ ((hocc i x).mpr hx), st.unprocessed_position i hi x hx⟩
  obtain ⟨R⟩ := group_ports hn (F i) st.branch st.connected st.disjoint (A i) (hA i)
    hmeet S hS hthree hfour (hW i)
  have hqExists (x : Fin n) (hx : x ∈ A i) : ∃ q, q ∈ R.branch x ∩ F i :=
    R.designated_nonempty x hx
  choose q hq using hqExists
  let nextPosition (x : Fin n) : Token → V :=
    if hx : x ∈ A i then Function.update (st.position x) (occurrence i) (q x hx)
      else st.position x
  have hpos_other (x : Fin n) (t : Token) (ht : t ≠ occurrence i) :
      nextPosition x t = st.position x t := by
    by_cases hx : x ∈ A i <;> simp [nextPosition, hx, ht]
  have hpos_current (x : Fin n) (hx : x ∈ A i) :
      nextPosition x (occurrence i) = q x hx := by simp [nextPosition, hx]
  have hremaining_mem (x : Fin n) (t : Token) (ht : t ∈ marks x) (hne : t ≠ occurrence i) :
      t ∈ remaining x := by
    by_cases hx : x ∈ A i
    · simp [remaining, hx, ht, hne]
    · simpa [remaining, hx] using ht
  have hremaining_vertex (x : Fin n) (t : Token) (ht : t ∈ remaining x) :
      st.position x t ∈ S x := Finset.mem_image.mpr ⟨t, ht, rfl⟩
  have hold (j : Fin p) (hj : j ∈ processed) (x : Fin n) (hx : x ∈ A j) :
      st.localBranch j x ⊆ R.branch x := by
    have hji : j ≠ i := fun h => hi (h ▸ hj)
    have htoken : occurrence j ≠ occurrence i := hinj.ne hji
    apply R.retains_connected_marked_set x (st.localBranch j x)
      (st.local_connected j hj x hx) (st.local_in_branch j hj x hx)
      ((hF hji).mono_left (st.local_in_piece j hj x hx))
      (st.position x (occurrence j))
    · exact hremaining_vertex x _ (hremaining_mem x _ ((hocc j x).mpr hx) htoken)
    · exact st.local_mark j hj x hx
  let nextLocal (j : Fin p) (x : Fin n) : Set V :=
    if j = i then R.branch x ∩ F i else st.localBranch j x
  refine ⟨
    { branch := R.branch
      connected := R.connected
      disjoint := R.disjoint
      position := nextPosition
      marks_in_branch := ?_
      unprocessed_position := ?_
      roots_fixed := ?_
      localBranch := nextLocal
      local_connected := ?_
      local_in_piece := ?_
      local_in_branch := ?_
      local_mark := ?_
      local_adjacent := ?_ }⟩
  · intro x t ht
    by_cases hx : x ∈ A i
    · by_cases hti : t = occurrence i
      · subst t
        rw [hpos_current x hx]
        exact (hq x hx).1
      · rw [hpos_other x t hti]
        exact R.marks x (hremaining_vertex x t (hremaining_mem x t ht hti))
    · have hremt : t ∈ remaining x := by simpa [remaining, hx] using ht
      have hpos : nextPosition x t = st.position x t := by simp [nextPosition, hx]
      rw [hpos]
      exact R.marks x (hremaining_vertex x t hremt)
  · intro j hj x hx
    have hji : j ≠ i := by intro h; subst j; exact hj (by simp)
    have hjold : j ∉ processed := fun h => hj (Finset.mem_insert_of_mem h)
    rw [hpos_other x _ (hinj.ne hji)]
    exact st.unprocessed_position j hjold x hx
  · intro x t ht hroot
    rw [hpos_other x t (hroot i).symm]
    exact st.roots_fixed x t ht hroot
  · intro j hj x hx
    rcases Finset.mem_insert.mp hj with rfl | hj
    · have hdef : nextLocal j x = R.branch x ∩ F j := by simp [nextLocal]
      rw [hdef]
      exact R.designated_connected x hx
    · have hji : j ≠ i := fun h => hi (h ▸ hj)
      have hdef : nextLocal j x = st.localBranch j x := by simp [nextLocal, hji]
      rw [hdef]
      exact st.local_connected j hj x hx
  · intro j hj x hx
    rcases Finset.mem_insert.mp hj with rfl | hj
    · simp [nextLocal]
    · have hji : j ≠ i := fun h => hi (h ▸ hj)
      simpa [nextLocal, hji] using st.local_in_piece j hj x hx
  · intro j hj x hx
    rcases Finset.mem_insert.mp hj with rfl | hj
    · simp [nextLocal]
    · have hji : j ≠ i := fun h => hi (h ▸ hj)
      simpa [nextLocal, hji] using hold j hj x hx
  · intro j hj x hx
    rcases Finset.mem_insert.mp hj with rfl | hj
    · rw [hpos_current x hx]
      simpa [nextLocal] using hq x hx
    · have hji : j ≠ i := fun h => hi (h ▸ hj)
      rw [hpos_other x _ (hinj.ne hji)]
      simpa [nextLocal, hji] using st.local_mark j hj x hx
  · intro j hj x hx y hy hxy
    rcases Finset.mem_insert.mp hj with rfl | hj
    · simpa [nextLocal] using R.designated_adjacent x hx y hy hxy
    · have hji : j ≠ i := fun h => hi (h ▸ hj)
      simpa [nextLocal, hji] using st.local_adjacent j hj x hx y hy hxy

/-- The processing induction of Lemma `root:groupglue`, with counted
mark tokens. Occurrence tokens are updated to permanent local marks.
All tokens outside their range keep their original vertices, so they
can represent the prescribed roots. -/
theorem glue_counted_marks [DecidableEq Token] {n p : ℕ} (hn : 1 ≤ n)
    (F : Fin p → Set V) (hF : Pairwise fun i j => Disjoint (F i) (F j))
    (A : Fin p → Finset (Fin n)) (hA : ∀ i, (A i).Nonempty)
    (hpair : ∀ x y, x ≠ y → ∃ i, x ∈ A i ∧ y ∈ A i)
    (hW : ∀ i, GroupWoven (G.induce (F i)) (A i).card (4 * n - (A i).card))
    (marks : Fin n → Finset Token) (hmarks : ∀ x, (marks x).Nonempty)
    (hbudget : ∀ x, (marks x).card ≤ 4)
    (occurrence : Fin p → Token) (hinj : Function.Injective occurrence)
    (hocc : ∀ i x, occurrence i ∈ marks x ↔ x ∈ A i)
    (initial : Fin n → Token → V) (C : Fin n → Set V)
    (hC : ∀ x, (G.induce (C x)).Connected)
    (hdisjoint : Pairwise fun x y => Disjoint (C x) (C y))
    (hinitial : ∀ x t, t ∈ marks x → initial x t ∈ C x)
    (hpiece : ∀ i x, x ∈ A i → initial x (occurrence i) ∈ F i) :
    ∃ M : CliqueModel G n, ∀ x t, t ∈ marks x →
      (∀ i, occurrence i ≠ t) → initial x t ∈ M.branch x := by
  classical
  have hstate (J : Finset (Fin p)) : Nonempty (State G F A marks occurrence initial J) := by
    induction J using Finset.induction_on with
    | empty => exact ⟨initialState F A marks occurrence initial C hC hdisjoint hinitial hpiece⟩
    | @insert i J hi ih =>
        obtain ⟨st⟩ := ih
        exact advance_state hn F hF A hA hW marks hmarks hbudget
          occurrence hinj hocc initial J st i hi
  obtain ⟨st⟩ := hstate Finset.univ
  let M : CliqueModel G n :=
    { branch := st.branch
      connected := st.connected
      disjoint := st.disjoint
      adjacent := by
        intro x y hxy
        obtain ⟨i, hx, hy⟩ := hpair x y hxy
        obtain ⟨z, hz, w, hw, hzw⟩ := st.local_adjacent i (Finset.mem_univ _) x hx y hy hxy
        exact ⟨z, st.local_in_branch i (Finset.mem_univ _) x hx hz,
          w, st.local_in_branch i (Finset.mem_univ _) y hy hw, hzw⟩ }
  refine ⟨M, ?_⟩
  intro x t ht hroot
  have hm := st.marks_in_branch x t ht
  rw [st.roots_fixed x t ht hroot] at hm
  exact hm

/-- The occurrence indices of a label in Lemma `root:groupglue`. -/
def occurrenceIndices {n p : ℕ} (A : Fin p → Finset (Fin n)) (x : Fin n) : Finset (Fin p) :=
  Finset.univ.filter fun i => x ∈ A i

/-- One token for each occurrence and an additional `none` token exactly
when the label has a prescribed root, as counted in Lemma `root:groupglue`. -/
def paperMarks {n p : ℕ} (A : Fin p → Finset (Fin n)) (roots : Fin n → Option V)
    (x : Fin n) : Finset (Option (Fin p)) :=
  (occurrenceIndices A x).image Option.some ∪
    ((roots x).map fun _ => (none : Option (Fin p))).toFinset

/-- The initial occupied vertices `S_x` in Lemma `root:groupglue`. -/
def initialGroup {n p : ℕ} (A : Fin p → Finset (Fin n))
    (occ : Fin p → Fin n → V) (roots : Fin n → Option V) (x : Fin n) : Finset V :=
  (occurrenceIndices A x).image (fun i => occ i x) ∪ (roots x).toFinset

/-- Initial positions of the counted marks in Lemma `root:groupglue`.
The fallback is used only for a nonexistent root token and has no effect
on any terminal set or retained root. -/
def initialPosition {n p : ℕ} (occ : Fin p → Fin n → V) (roots : Fin n → Option V)
    (fallback : Fin n → V) (x : Fin n) : Option (Fin p) → V
  | some i => occ i x
  | none => (roots x).getD (fallback x)

omit [DecidableEq V] in
/-- Occurrence-token membership is exactly the paper's occurrence
relation, independently of the optional prescribed root. -/
theorem mem_paperMarks_some {n p : ℕ} (A : Fin p → Finset (Fin n))
    (roots : Fin n → Option V) (i : Fin p) (x : Fin n) :
    some i ∈ paperMarks A roots x ↔ x ∈ A i := by
  cases hr : roots x <;> simp [paperMarks, occurrenceIndices, hr]

/-- The counted-token positions have exactly the initial occupied
vertex set specified by Lemma `root:groupglue`. -/
theorem occupied_paperMarks {n p : ℕ} (A : Fin p → Finset (Fin n))
    (occ : Fin p → Fin n → V) (roots : Fin n → Option V) (fallback : Fin n → V)
    (x : Fin n) :
    occupied (paperMarks A roots x) (initialPosition occ roots fallback x) =
      initialGroup A occ roots x := by
  cases hr : roots x <;>
    simp [occupied, paperMarks, initialGroup, initialPosition, hr,
      Finset.image_image, Function.comp_def]

omit [DecidableEq V] in
/-- Initially, different counted tokens of a label occupy different
vertices, since its occurrences lie in disjoint pieces and its root
avoids all occurrences. Thus the initial token count equals `|S_x|`,
as required by the proof of Lemma `root:groupglue`. -/
theorem initialPosition_injOn_paperMarks {n p : ℕ}
    (F : Fin p → Set V) (hF : Pairwise fun i j => Disjoint (F i) (F j))
    (A : Fin p → Finset (Fin n)) (occ : Fin p → Fin n → V)
    (hpiece : ∀ i x, x ∈ A i → occ i x ∈ F i) (roots : Fin n → Option V)
    (havoid : ∀ x r, roots x = some r → ∀ i y, y ∈ A i → r ≠ occ i y)
    (fallback : Fin n → V) (x : Fin n) :
    Set.InjOn (initialPosition occ roots fallback x) (paperMarks A roots x : Set _) := by
  intro a ha b hb heq
  cases a with
  | none =>
      cases b with
      | none => rfl
      | some j =>
          cases hr : roots x with
          | none => simp [paperMarks, hr] at ha
          | some r =>
              have heq' : r = occ j x := by simpa [initialPosition, hr] using heq
              exact (havoid x r hr j x ((mem_paperMarks_some A roots j x).mp hb) heq').elim
  | some i =>
      cases b with
      | none =>
          cases hr : roots x with
          | none => simp [paperMarks, hr] at hb
          | some r =>
              have heq' : r = occ i x := by simpa [initialPosition, hr] using heq.symm
              exact (havoid x r hr i x ((mem_paperMarks_some A roots i x).mp ha) heq').elim
      | some j =>
          have hi := (mem_paperMarks_some A roots i x).mp ha
          have hj := (mem_paperMarks_some A roots j x).mp hb
          have heq' : occ i x = occ j x := by simpa [initialPosition] using heq
          have hij : i = j := by
            by_contra hne
            have hjF : occ i x ∈ F j := heq'.symm ▸ hpiece j x hj
            exact Set.disjoint_left.mp (hF hne) (hpiece i x hi) hjF
          exact congrArg Option.some hij

/-- Lemma `root:groupglue` (10.7) in its occurrence/root formulation.
The hypothesis bounds the cardinality of the initial occupied set,
exactly as in the paper. Distinct initial vertices convert this bound
to the fixed counted-token budget before any permanent marks coincide. -/
theorem group_glue {n p : ℕ} (hn : 1 ≤ n) (_hp : 1 ≤ p)
    (F : Fin p → Set V) (hF : Pairwise fun i j => Disjoint (F i) (F j))
    (A : Fin p → Finset (Fin n)) (hA : ∀ i, (A i).Nonempty)
    (hcover : ∀ x, ∃ i, x ∈ A i)
    (hpair : ∀ x y, x ≠ y → ∃ i, x ∈ A i ∧ y ∈ A i)
    (hW : ∀ i, GroupWoven (G.induce (F i)) (A i).card (4 * n - (A i).card))
    (occ : Fin p → Fin n → V) (hpiece : ∀ i x, x ∈ A i → occ i x ∈ F i)
    (_hoccDistinct : ∀ i x y, x ∈ A i → y ∈ A i → occ i x = occ i y → x = y)
    (roots : Fin n → Option V)
    (_hrootDistinct : ∀ x y r s, roots x = some r → roots y = some s → r = s → x = y)
    (havoid : ∀ x r, roots x = some r → ∀ i y, y ∈ A i → r ≠ occ i y)
    (hcard : ∀ x, (initialGroup A occ roots x).card ≤ 4)
    (C : Fin n → Set V) (hC : ∀ x, (G.induce (C x)).Connected)
    (hdisjoint : Pairwise fun x y => Disjoint (C x) (C y))
    (hrealises : ∀ x, (initialGroup A occ roots x : Set V) ⊆ C x) :
    ∃ M : CliqueModel G n, ∀ x r, roots x = some r → r ∈ M.branch x := by
  classical
  let fallback (x : Fin n) : V := occ (hcover x).choose x
  let marks := paperMarks A roots
  let initial := initialPosition occ roots fallback
  have hmarks (x : Fin n) : (marks x).Nonempty := by
    obtain ⟨i, hi⟩ := hcover x
    exact ⟨some i, (mem_paperMarks_some A roots i x).mpr hi⟩
  have hbudget (x : Fin n) : (marks x).card ≤ 4 := by
    calc
      (marks x).card = (occupied (marks x) (initial x)).card :=
        (Finset.card_image_of_injOn
          (initialPosition_injOn_paperMarks F hF A occ hpiece roots havoid fallback x)).symm
      _ = (initialGroup A occ roots x).card :=
        congrArg Finset.card (occupied_paperMarks A occ roots fallback x)
      _ ≤ 4 := hcard x
  have hinitial : ∀ x t, t ∈ marks x → initial x t ∈ C x := by
    intro x t ht
    apply hrealises x
    rw [← occupied_paperMarks A occ roots fallback x]
    exact Finset.mem_image.mpr ⟨t, ht, rfl⟩
  have hocc : ∀ i x, some i ∈ marks x ↔ x ∈ A i := mem_paperMarks_some A roots
  have hpiece' : ∀ i x, x ∈ A i → initial x (some i) ∈ F i := hpiece
  obtain ⟨M, hroot⟩ := glue_counted_marks hn F hF A hA hpair hW marks hmarks hbudget
    Option.some (Option.some_injective _) hocc initial C hC hdisjoint hinitial hpiece'
  refine ⟨M, ?_⟩
  intro x r hr
  have ht : none ∈ marks x := by simp [marks, paperMarks, hr]
  have hv := hroot x none ht (by intro i; simp)
  simpa [initial, initialPosition, hr] using hv

end GroupGlue
end HadwigerConstant.Graph
