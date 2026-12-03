import HadwigerConstant.NorinSteiner.Vendor.WoodTweaking.TW16Defs

/-!
# Thomas–Wollan Theorem 1.6: Claim 4.10, Lemma O0 and the class facts D9

Blueprint `HadwigerConstant/TW16_blueprint.md`, §6 and §2 D9.

* `claimD9 : ClaimD9 O` (from `ClaimRelInv`, `Claim4_5`, `Claim4_7`);
* `claimO0 : ClaimO0 G P` (from `Claim4_10`; `Nat.find` on `μ`);
* `claim4_10 : Claim4_10 G P` (Case A: concrete position analysis on a path with
  5 or 6 vertices; Case B: block counting plus `EgawaKKY`).
-/

namespace HadwigerConstant
namespace TW16

open HadwigerLean HadwigerLean.Linkedness PL

set_option linter.unusedSectionVars false

universe u

variable {V : Type u} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {k : ℕ} {P : IndexedPairs (Fin k) V}

/-! ## D9 -/

/-- **D9 class facts.** -/
theorem claimD9 (_S : Setting G P) (hRelInv : ClaimRelInv G P) (h45 : Claim4_5 G P)
    (h47 : Claim4_7 G P) (O : Opt G P) : ClaimD9 O := by
  refine ⟨h45 O.L0 O.minimal O.i O.unres O.b0 (Finset.card_pos.mp O.pos), fun L hL => ?_⟩
  obtain ⟨hm, hu⟩ := hRelInv O.i O.L0 L O.minimal O.unres hL
  exact ⟨hm, hu, h47.1 O.i O.L0 L hL O.b0, h47.1 O.i O.L0 L hL (!O.b0)⟩

/-! ## Lemma O0 -/

/-- **Lemma O0**: from Claim 4.10, A1, A2. -/
theorem claimO0 (S : Setting G P) (h410 : Claim4_10 G P) : ClaimO0 G P := by
  classical
  obtain ⟨L0, hL0⟩ := claimA1 (G := G) (P := P)
  obtain ⟨i, hi⟩ := claimA2 (G := G) (P := P) S.hnot L0
  rcases h410 L0 i hL0 hi with ⟨L, j, hL, hj, hS, hT⟩ | ⟨c, hc, hlink⟩
  · right
    let μ : PL G P → Fin k → ℕ := fun L j => min (L.cl j true).card (L.cl j false).card
    have hex : ∃ n, ∃ L : PL G P, ∃ j, L.Minimal ∧ L.seq j = [] ∧ 0 < μ L j ∧ μ L j = n :=
      ⟨_, L, j, hL, hj, by
        simp only [μ, lt_min_iff]
        exact ⟨Finset.card_pos.mpr hS, Finset.card_pos.mpr hT⟩, rfl⟩
    obtain ⟨L1, i1, hL1, hi1, hpos, hμ⟩ := Nat.find_spec hex
    have hO3 : ∀ L' : PL G P, L'.Minimal → ∀ i', L'.seq i' = [] →
        μ L' i' = 0 ∨ μ L1 i1 ≤ μ L' i' := by
      intro L' hL' i' hi'
      rcases Nat.eq_zero_or_pos (μ L' i') with h0 | hp
      · exact Or.inl h0
      · right
        rw [hμ]
        exact Nat.find_min' hex ⟨L', i', hL', hi', hp, rfl⟩
    by_cases hle : (L1.cl i1 true).card ≤ (L1.cl i1 false).card
    · have hμ1 : μ L1 i1 = (L1.cl i1 true).card := by simp [μ, hle]
      exact ⟨{ L0 := L1, i := i1, b0 := true, minimal := hL1, unres := hi1
               pos := by rw [← hμ1]; exact hpos
               le := hle
               O3 := fun L' hL' i' hi' => by
                 have := hO3 L' hL' i' hi'
                 rw [hμ1] at this
                 exact this }⟩
    · have hle' : (L1.cl i1 false).card ≤ (L1.cl i1 true).card := by omega
      have hμ1 : μ L1 i1 = (L1.cl i1 false).card := by simp [μ, hle']
      exact ⟨{ L0 := L1, i := i1, b0 := false, minimal := hL1, unres := hi1
               pos := by rw [← hμ1]; exact hpos
               le := hle'
               O3 := fun L' hL' i' hi' => by
                 have := hO3 L' hL' i' hi'
                 rw [hμ1] at this
                 exact this }⟩
  · exact Or.inl ⟨_, hc, hlink⟩

/-! ## Claim 4.10: generic helpers -/

/-- Alternative (I) of Claim 4.10. -/
abbrev claim410_I (G : SimpleGraph V) [DecidableRel G.Adj] (P : IndexedPairs (Fin k) V) : Prop :=
  ∃ (L : PL G P) (j : Fin k), L.Minimal ∧ L.seq j = [] ∧ (L.cl j true).Nonempty ∧
    (L.cl j false).Nonempty

theorem claim410_sum_swap2 (f g : Fin k → ℕ) (i j : Fin k) (hij : i ≠ j)
    (h : ∀ x, x ≠ i → x ≠ j → f x = g x) :
    ∑ x, f x + g i + g j = ∑ x, g x + f i + f j := by
  have hj : j ∈ (Finset.univ : Finset (Fin k)).erase i :=
    Finset.mem_erase.2 ⟨hij.symm, Finset.mem_univ _⟩
  rw [← Finset.add_sum_erase _ f (Finset.mem_univ i), ← Finset.add_sum_erase _ f hj,
    ← Finset.add_sum_erase _ g (Finset.mem_univ i), ← Finset.add_sum_erase _ g hj]
  have : ∑ x ∈ (Finset.univ.erase i).erase j, f x = ∑ x ∈ (Finset.univ.erase i).erase j, g x :=
    Finset.sum_congr rfl (fun x hx => by
      simp only [Finset.mem_erase] at hx
      exact h x hx.2.1 hx.1)
  omega

/-- A terminal of pair `i` lies on no list of another index. -/
theorem claim410_terminal_not_mem (S : Setting G P) (L : PL G P) {i j : Fin k} (hij : i ≠ j)
    {x : V} (hx : x = P.start i ∨ x = P.finish i) : x ∉ L.seq j := by
  intro hxj
  have hX : x ∈ terminalFinset P := by
    rcases hx with rfl | rfl <;> simp
  have hd := Set.disjoint_left.mp (S.hP hij)
  have hxi : x ∈ P.terminals i := by
    rcases hx with rfl | rfl <;> simp [IndexedPairs.terminals]
  have hxj' : x ∈ P.terminals j := by
    rcases (L.ok j).avoid x hxj hX with h | h <;> simp [IndexedPairs.terminals, h]
  exact hd hxi hxj'

theorem claim410_term_mem (P : IndexedPairs (Fin k) V) (i : Fin k) (b : Bool) :
    term P i b ∈ terminalFinset P := by
  cases b <;> simp

theorem claim410_term_cases (P : IndexedPairs (Fin k) V) (i : Fin k) (b : Bool) :
    term P i b = P.start i ∨ term P i b = P.finish i := by
  cases b <;> simp

theorem claim410_getLast_cons_append {α : Type*} (s : α) (w : List α) (t : α) :
    (s :: (w ++ [t])).getLast? = some t := by
  rw [← List.cons_append]; exact List.getLast?_concat

/-- `PathOK` for a list oriented from `term i b` to `term i !b` (reversed if `b = false`). -/
theorem claim410_pathOK_orient (i : Fin k) (b : Bool) (l : List V)
    (hchain : l.IsChain G.Adj) (hnd : l.Nodup)
    (hhead : l.head? = some (term P i b)) (hlast : l.getLast? = some (term P i (!b)))
    (hshort : l.length ≤ 6)
    (havoid : ∀ x ∈ l, x ∈ terminalFinset P → x = P.start i ∨ x = P.finish i) :
    PathOK G P i (if b then l else l.reverse) := by
  cases b
  · simp only [Bool.false_eq_true, ↓reduceIte]
    refine ⟨?_, List.nodup_reverse.mpr hnd, fun _ => ?_, fun _ => ?_, by simpa using hshort,
      fun x hx => havoid x (List.mem_reverse.mp hx)⟩
    · rw [List.isChain_reverse]; exact hchain.imp (fun a b h => h.symm)
    · rw [List.head?_reverse]; simpa using hlast
    · rw [List.getLast?_reverse]; simpa using hhead
  · simp only [↓reduceIte]
    exact ⟨hchain, hnd, fun _ => by simpa using hhead, fun _ => by simpa using hlast, hshort,
      havoid⟩

/-- **Swap** (A4 + A5): replace the resolved path `p_j` by `⊥` and route the unresolved `i`
along `term i b, w, term i !b`, of no greater length. The result is minimal with `j`
unresolved. -/
theorem claim410_build (S : Setting G P) (hA4 : ClaimA4 G P) {L : PL G P} (hL : L.Minimal)
    {i j : Fin k} (hi : L.seq i = []) (hj : L.seq j ≠ []) (b : Bool) (w : List V)
    (hchain : (term P i b :: (w ++ [term P i (!b)])).IsChain G.Adj) (hnd : w.Nodup)
    (hw : ∀ x ∈ w, x ∉ terminalFinset P ∧ (x ∈ L.seq j ∨ x ∉ L.verts))
    (hlen : w.length + 2 ≤ (L.seq j).length) :
    ∃ L' : PL G P, L'.Minimal ∧ L'.seq j = [] ∧
      (∀ x ∈ L'.verts, x ∈ terminalFinset P ∨ x ∈ w ∨ ∃ j', j' ≠ j ∧ x ∈ L.seq j') ∧
      (∀ j', j' ≠ j → ∀ x ∈ L.seq j', x ∈ L'.verts) := by
  classical
  have hij : i ≠ j := fun h => hj (h ▸ hi)
  set s := term P i b with hs
  set t := term P i (!b) with ht
  set l := s :: (w ++ [t]) with hl
  have hst : s ≠ t := by cases b <;> simp [s, t, S.hne i, (S.hne i).symm]
  have hsX : s ∈ terminalFinset P := claim410_term_mem P i b
  have htX : t ∈ terminalFinset P := claim410_term_mem P i (!b)
  have hsi : s = P.start i ∨ s = P.finish i := claim410_term_cases P i b
  have hti : t = P.start i ∨ t = P.finish i := claim410_term_cases P i (!b)
  have hsw : s ∉ w := fun h => (hw s h).1 hsX
  have htw : t ∉ w := fun h => (hw t h).1 htX
  have hlnd : l.Nodup := by
    simp only [l, List.nodup_cons, List.mem_append, List.mem_singleton, not_or]
    refine ⟨⟨hsw, hst⟩, List.nodup_append.mpr ⟨hnd, List.nodup_singleton _, ?_⟩⟩
    intro a ha c hc
    rw [List.mem_singleton] at hc
    subst hc
    rintro rfl
    exact htw ha
  have hmem : ∀ x ∈ l, x = s ∨ x = t ∨ x ∈ w := by
    intro x hx
    simp only [l, List.mem_cons, List.mem_append] at hx
    tauto
  set l' := if b then l else l.reverse with hl'
  have hl'mem : ∀ x, x ∈ l' ↔ x ∈ l := by intro x; cases b <;> simp [l']
  have hok : PathOK G P i l' :=
    claim410_pathOK_orient i b l hchain hlnd (by simp [l, hs]) (claim410_getLast_cons_append s w t)
      (by have := (L.ok j).short; simp [l]; omega) (fun x hx hX => by
        rcases hmem x hx with h | h | h
        · exact h ▸ hsi
        · exact h ▸ hti
        · exact absurd hX (hw x h).1)
  have hl'ne : l' ≠ [] := by cases b <;> simp [l', l]
  have hl'len : l'.length = w.length + 2 := by cases b <;> simp [l', l]
  let q : Fin k → List V := fun x => if x = i then l' else []
  have hqi : q i = l' := by simp [q]
  have hqj : q j = [] := by simp [q, hij.symm]
  obtain ⟨L', hL'⟩ := hA4 L {i, j} q
    (by
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx
      · rw [hqi]; exact hok
      · rw [Finset.mem_singleton.mp hx, hqj]; exact (PL.empty G P).ok j)
    (by
      intro x hx y hy hxy z hz
      rcases Finset.mem_insert.mp hx with rfl | hx
      · rcases Finset.mem_insert.mp hy with rfl | hy
        · exact absurd rfl hxy
        · rw [Finset.mem_singleton.mp hy, hqj]; simp
      · rw [Finset.mem_singleton.mp hx, hqj] at hz; simp at hz)
    (by
      intro x hx y hy z hz
      have hyi : y ≠ i := fun h => hy (by simp [h])
      have hyj : y ≠ j := fun h => hy (by simp [h])
      rcases Finset.mem_insert.mp hx with rfl | hx
      · rw [hqi, hl'mem] at hz
        rcases hmem z hz with h | h | h
        · exact claim410_terminal_not_mem S L hyi.symm (h ▸ hsi)
        · exact claim410_terminal_not_mem S L hyi.symm (h ▸ hti)
        · rcases (hw z h).2 with h' | h'
          · exact L.disj j y hyj.symm z h'
          · exact fun hzy => h' (mem_verts.mpr (Or.inr ⟨y, hzy⟩))
      · rw [Finset.mem_singleton.mp hx, hqj] at hz; simp at hz)
  have hseq : ∀ x, L'.seq x = if x = i then l' else if x = j then [] else L.seq x := by
    intro x
    rw [hL']
    by_cases hxi : x = i
    · subst hxi; simp [q]
    · by_cases hxj : x = j
      · subst hxj; simp [q, hxi]
      · simp [q, hxi, hxj]
  have hL'i : L'.seq i = l' := by rw [hseq]; simp
  have hL'j : L'.seq j = [] := by rw [hseq]; simp [hij.symm]
  have hL'o : ∀ x, x ≠ i → x ≠ j → L'.seq x = L.seq x := by
    intro x h1 h2; rw [hseq]; simp [h1, h2]
  -- bookkeeping
  have hU : L'.used.card = L.used.card := by
    unfold PL.used
    rw [Finset.card_filter, Finset.card_filter]
    have := claim410_sum_swap2 (fun x => if L'.seq x ≠ [] then 1 else 0)
      (fun x => if L.seq x ≠ [] then 1 else 0) i j hij (fun x h1 h2 => by
        simp only [hL'o x h1 h2])
    simp only [ne_eq] at this ⊢
    simp only [hL'i, hL'j, hi, hl'ne, hj, not_true_eq_false, not_false_eq_true,
      ↓reduceIte] at this
    omega
  have hT : L'.totLen ≤ L.totLen := by
    unfold PL.totLen
    have := claim410_sum_swap2 (fun x => (L'.seq x).length - 1)
      (fun x => (L.seq x).length - 1) i j hij (fun x h1 h2 => by simp only [hL'o x h1 h2])
    simp only [hL'i, hL'j, hi, hl'len, List.length_nil] at this
    omega
  obtain ⟨hmin, -⟩ := claimA5 L L' hL hU hT
  refine ⟨L', hmin, hL'j, ?_, ?_⟩
  · intro x hx
    rcases mem_verts.mp hx with h | ⟨j', hj'⟩
    · exact Or.inl h
    · by_cases h1 : j' = i
      · subst h1
        rw [hL'i, hl'mem] at hj'
        rcases hmem x hj' with h | h | h
        · exact Or.inl (h ▸ hsX)
        · exact Or.inl (h ▸ htX)
        · exact Or.inr (Or.inl h)
      · by_cases h2 : j' = j
        · subst h2; rw [hL'j] at hj'; simp at hj'
        · exact Or.inr (Or.inr ⟨j', h2, hL'o j' h1 h2 ▸ hj'⟩)
  · intro j' hj' x hx
    by_cases h1 : j' = i
    · subst h1; rw [hi] at hx; simp at hx
    · exact mem_verts.mpr (Or.inr ⟨j', (hL'o j' h1 hj').symm ▸ hx⟩)

/-- Access to `term i !b` from any vertex outside `V(L)` when `cl L i b = ∅` (A7, via 4.4(c)). -/
theorem claim410_access (hC44 : Claim4_4 G P) {L : PL G P} (hL : L.Minimal) {i : Fin k}
    (hi : L.seq i = []) {b : Bool} (hclb : L.cl i b = ∅) {y : V} (hy : y ∉ L.verts) :
    ∃ r : List V, r.length ≤ 1 ∧ (∀ z ∈ r, z ∉ L.verts) ∧ y ∉ r ∧
      (y :: (r ++ [term P i (!b)])).IsChain G.Adj := by
  have hy' : y ∈ L.cl i (!b) := by
    have h := (hC44 L hL i hi b).2.2
    have hmem : y ∈ L.cl i b ∪ L.cl i (!b) := by rw [h]; simp [hy]
    rw [hclb, Finset.empty_union] at hmem
    exact hmem
  rcases (mem_cl.mp hy').2 with h | ⟨q, hq, hyq⟩
  · refine ⟨[], by simp, by simp, by simp, ?_⟩
    simp only [List.nil_append, List.isChain_pair]
    exact ((mem_nbr.mp h).1).symm
  · refine ⟨[q], by simp, by simpa using (mem_nbr.mp hq).2, by simpa using hyq.ne, ?_⟩
    simp [List.isChain_cons_cons, hyq, (mem_nbr.mp hq).1.symm]

/-- **Swap through an outside vertex**: route `i` along `term i b, m, y, (q), term i !b`, where
`m` consists of vertices of `p_j` and `y ∉ V(L)`. -/
theorem claim410_build2 (S : Setting G P) (hA4 : ClaimA4 G P) (hC44 : Claim4_4 G P)
    {L : PL G P} (hL : L.Minimal) {i j : Fin k} (hi : L.seq i = []) (hj : L.seq j ≠ [])
    {b : Bool} (hclb : L.cl i b = ∅) (m : List V)
    (hm : ∀ x ∈ m, x ∈ L.seq j ∧ x ∉ terminalFinset P) (hmnd : m.Nodup)
    {y : V} (hy : y ∉ L.verts) (hchain : (term P i b :: (m ++ [y])).IsChain G.Adj)
    (hlen : m.length + 4 ≤ (L.seq j).length) :
    ∃ L' : PL G P, L'.Minimal ∧ L'.seq j = [] ∧
      (∀ x ∈ L.seq j, x ∉ terminalFinset P → x ∉ m → x ∉ L'.verts) ∧
      (∀ x ∈ L.verts, x ∉ L'.verts → x ∈ L.seq j) := by
  obtain ⟨r, hr1, hr, hyr, hrc⟩ := claim410_access hC44 hL hi hclb hy
  have hmL : ∀ x ∈ m, x ∈ L.verts := fun x hx => mem_verts.mpr (Or.inr ⟨j, (hm x hx).1⟩)
  have hrnd : r.Nodup := by
    match r, hr1 with
    | [], _ => simp
    | [_], _ => simp
  have hchain' : (term P i b :: ((m ++ y :: r) ++ [term P i (!b)])).IsChain G.Adj := by
    have h := List.IsChain.append_overlap (l₁ := term P i b :: m) (l₂ := [y])
      (l₃ := r ++ [term P i (!b)]) (by simpa using hchain) (by simpa using hrc) (by simp)
    simpa using h
  obtain ⟨L', hL', hj', hver, hsub⟩ := claim410_build S hA4 hL hi hj b (m ++ y :: r) hchain'
    (by
      rw [List.nodup_append]
      refine ⟨hmnd, List.nodup_cons.mpr ⟨hyr, hrnd⟩, ?_⟩
      intro a ha c hc
      rintro rfl
      rcases List.mem_cons.mp hc with rfl | hc
      · exact hy (hmL _ ha)
      · exact hr _ hc (hmL _ ha))
    (by
      intro x hx
      rcases List.mem_append.mp hx with hx | hx
      · exact ⟨(hm x hx).2, Or.inl (hm x hx).1⟩
      · have hxL : x ∉ L.verts := by
          rcases List.mem_cons.mp hx with rfl | hx
          · exact hy
          · exact hr x hx
        exact ⟨fun h => hxL (L.terminalFinset_subset_verts h), Or.inr hxL⟩)
    (by simp; omega)
  refine ⟨L', hL', hj', ?_, ?_⟩
  · intro x hx hxX hxm hxL'
    have hxL : x ∈ L.verts := mem_verts.mpr (Or.inr ⟨j, hx⟩)
    rcases hver x hxL' with h | h | ⟨j', hj'j, hxj'⟩
    · exact hxX h
    · rcases List.mem_append.mp h with h | h
      · exact hxm h
      · rcases List.mem_cons.mp h with rfl | h
        · exact hy hxL
        · exact hr x h hxL
    · exact L.disj j j' (Ne.symm hj'j) x hx hxj'
  · intro x hx hxL'
    rcases mem_verts.mp hx with h | ⟨j', hxj'⟩
    · exact absurd (L'.terminalFinset_subset_verts h) hxL'
    · by_cases h : j' = j
      · exact h ▸ hxj'
      · exact absurd (hsub j' h x hxj') hxL'

/-- Alternative (I) from two outside neighbours of `s_j`, `t_j`. -/
theorem claim410_finish {L : PL G P} {j : Fin k} (hL : L.Minimal) (hj : L.seq j = [])
    {x1 x2 : V} (h1 : x1 ∉ L.verts) (h2 : x2 ∉ L.verts) (ha1 : G.Adj (P.start j) x1)
    (ha2 : G.Adj (P.finish j) x2) : claim410_I G P :=
  ⟨L, j, hL, hj, ⟨x1, nbr_subset_cl _ _ _ (mem_nbr.mpr ⟨ha1, h1⟩)⟩,
    ⟨x2, nbr_subset_cl _ _ _ (mem_nbr.mpr ⟨ha2, h2⟩)⟩⟩

/-- A vertex of `p_j` outside `V(L')` has a neighbour outside `V(L)` (4.3 for `L'`; the
corrected bound `6` beats the at most `5` other vertices of `p_j`). -/
theorem claim410_extra (hC43 : Claim4_3 G P) {L L' : PL G P} {j : Fin k} (hL' : L'.Minimal)
    (hj' : L'.seq j = []) (hsub : ∀ x ∈ L.verts, x ∉ L'.verts → x ∈ L.seq j)
    {x : V} (hxj : x ∈ L.seq j) (hx : x ∉ L'.verts) :
    ∃ y, G.Adj x y ∧ y ∉ L.verts := by
  classical
  by_contra hcon
  push Not at hcon
  have h6 := hC43 L' hL' j hj' x hx
  have hsub2 : G.neighborFinset x ∩ (L'.nbr j true ∪ L'.nbr j false) ⊆
      (L.seq j).toFinset.erase x := by
    intro y hy
    simp only [Finset.mem_inter, SimpleGraph.mem_neighborFinset, Finset.mem_union] at hy
    have hyL' : y ∉ L'.verts := by rcases hy.2 with h | h <;> exact (mem_nbr.mp h).2
    exact Finset.mem_erase.mpr ⟨(G.ne_of_adj hy.1).symm,
      List.mem_toFinset.mpr (hsub y (hcon y hy.1) hyL')⟩
  have h7 := Finset.card_le_card hsub2
  rw [Finset.card_erase_of_mem (List.mem_toFinset.mpr hxj)] at h7
  have h1 := List.toFinset_card_le (L.seq j)
  have h2 := (L.ok j).short
  omega

/-- Finishing move: a middle vertex `x` of `p_j` adjacent to `s` and to some `y ∉ V(L)`. -/
theorem claim410_middle (S : Setting G P) (hA4 : ClaimA4 G P) (hC44 : Claim4_4 G P)
    {L : PL G P} (hL : L.Minimal) {i j : Fin k} (hi : L.seq i = []) (hj : L.seq j ≠ [])
    {b : Bool} (hclb : L.cl i b = ∅) (hlen : 5 ≤ (L.seq j).length)
    {x y e1 e2 : V} (hx : x ∈ L.seq j) (hxX : x ∉ terminalFinset P)
    (hsx : G.Adj (term P i b) x) (hy : y ∉ L.verts) (hxy : G.Adj x y)
    (he1 : e1 ∈ L.seq j) (he1X : e1 ∉ terminalFinset P) (he1x : e1 ≠ x)
    (hse1 : G.Adj (P.start j) e1)
    (he2 : e2 ∈ L.seq j) (he2X : e2 ∉ terminalFinset P) (he2x : e2 ≠ x)
    (hse2 : G.Adj (P.finish j) e2) : claim410_I G P := by
  obtain ⟨L', hL', hj', hout, -⟩ := claim410_build2 S hA4 hC44 hL hi hj hclb [x]
    (fun z hz => by rw [List.mem_singleton.mp hz]; exact ⟨hx, hxX⟩) (by simp) hy (by simp [List.isChain_cons_cons, hsx, hxy])
    (by simp; omega)
  exact claim410_finish hL' hj' (hout e1 he1 he1X (by simpa using he1x))
    (hout e2 he2 he2X (by simpa using he2x)) hse1 hse2

/-- Finishing move through an intermediate `L'`. -/
theorem claim410_via (S : Setting G P) (hA4 : ClaimA4 G P) (hC43 : Claim4_3 G P)
    (hC44 : Claim4_4 G P)
    {L : PL G P} (hL : L.Minimal) {i j : Fin k} (hi : L.seq i = []) (hj : L.seq j ≠ [])
    {b : Bool} (hclb : L.cl i b = ∅) (hlen : 5 ≤ (L.seq j).length)
    {L' : PL G P} (hL' : L'.Minimal) (hj' : L'.seq j = [])
    (hsub : ∀ x ∈ L.verts, x ∉ L'.verts → x ∈ L.seq j)
    {x e1 e2 : V} (hx : x ∈ L.seq j) (hxL' : x ∉ L'.verts) (hxX : x ∉ terminalFinset P)
    (hsx : G.Adj (term P i b) x)
    (he1 : e1 ∈ L.seq j) (he1X : e1 ∉ terminalFinset P) (he1x : e1 ≠ x)
    (hse1 : G.Adj (P.start j) e1)
    (he2 : e2 ∈ L.seq j) (he2X : e2 ∉ terminalFinset P) (he2x : e2 ≠ x)
    (hse2 : G.Adj (P.finish j) e2) : claim410_I G P := by
  obtain ⟨y, hxy, hy⟩ := claim410_extra hC43 hL' hj' hsub hx hxL'
  exact claim410_middle S hA4 hC44 hL hi hj hclb hlen hx hxX hsx hy hxy he1 he1X he1x hse1
    he2 he2X he2x hse2

/-- Counting: `N` meets a set `T` of at most 6 elements in at least 5, so of two distinct
elements of `T` one is in `N`. -/
theorem claim410_two_adj {T N : Finset V} (hT : T.card ≤ 6) (h5 : 5 ≤ (N ∩ T).card)
    {x y : V} (hx : x ∈ T) (hy : y ∈ T) (hxy : x ≠ y) : x ∈ N ∨ y ∈ N := by
  by_contra h
  push Not at h
  have hsub : N ∩ T ⊆ (T.erase x).erase y := by
    intro z hz
    rw [Finset.mem_inter] at hz
    refine Finset.mem_erase.mpr ⟨?_, Finset.mem_erase.mpr ⟨?_, hz.2⟩⟩
    · rintro rfl; exact h.2 hz.1
    · rintro rfl; exact h.1 hz.1
  have h1 := Finset.card_le_card hsub
  rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hxy.symm, hy⟩),
    Finset.card_erase_of_mem hx] at h1
  omega

theorem claim410_all_adj {T N : Finset V} (hT : T.card ≤ 5) (h5 : 5 ≤ (N ∩ T).card)
    {x : V} (hx : x ∈ T) : x ∈ N := by
  by_contra h
  have hsub : N ∩ T ⊆ T.erase x := by
    intro z hz
    rw [Finset.mem_inter] at hz
    exact Finset.mem_erase.mpr ⟨by rintro rfl; exact h hz.1, hz.2⟩
  have h1 := Finset.card_le_card hsub
  rw [Finset.card_erase_of_mem hx] at h1
  omega

/-- If `N ∩ T ⊆ {a, c}` has at least two elements, then `a, c ∈ N`. -/
theorem claim410_both {T N : Finset V} {a c : V} (hsub : N ∩ T ⊆ {a, c})
    (h2 : 2 ≤ (N ∩ T).card) : a ∈ N ∧ c ∈ N := by
  have hcard := Finset.card_le_card hsub
  have heq : N ∩ T = {a, c} := by
    apply Finset.eq_of_subset_of_card_le hsub
    exact (Finset.card_le_two).trans h2
  have ha : a ∈ N ∩ T := heq ▸ by simp
  have hc : c ∈ N ∩ T := heq ▸ by simp
  exact ⟨(Finset.mem_inter.mp ha).1, (Finset.mem_inter.mp hc).1⟩

theorem claim410_mem1 {L : PL G P} {j : Fin k} {x : V} (hx : x ∈ L.seq j)
    (hxX : x ∉ terminalFinset P) : ∀ z ∈ [x], z ∈ L.seq j ∧ z ∉ terminalFinset P := by
  intro z hz
  rw [List.mem_singleton.mp hz]
  exact ⟨hx, hxX⟩

theorem claim410_mem2 {L : PL G P} {j : Fin k} {x y : V} (hx : x ∈ L.seq j)
    (hxX : x ∉ terminalFinset P) (hy : y ∈ L.seq j) (hyX : y ∉ terminalFinset P) :
    ∀ z ∈ [x, y], z ∈ L.seq j ∧ z ∉ terminalFinset P := by
  intro z hz
  rcases List.mem_pair.mp hz with rfl | rfl
  · exact ⟨hx, hxX⟩
  · exact ⟨hy, hyX⟩

/-! ## Claim 4.10, Case A -/

/-- Case A with `ℓ = 4` (`p_j` has five vertices). -/
theorem claim410_caseA5 (S : Setting G P) (hA4 : ClaimA4 G P) (hC42a : Claim4_2a G P)
    (hC43 : Claim4_3 G P) (hC44 : Claim4_4 G P) {L : PL G P} (hL : L.Minimal) {i : Fin k}
    (hi : L.seq i = []) {b : Bool} (hclb : L.cl i b = ∅) {v : V} (hv : v ∉ L.verts)
    {j : Fin k} {x0 x1 x2 x3 x4 : V} (hp : L.seq j = [x0, x1, x2, x3, x4])
    (hs5 : 5 ≤ (G.neighborFinset (term P i b) ∩ (L.seq j).toFinset).card)
    (hv2 : 2 ≤ (G.neighborFinset v ∩ (L.seq j).toFinset).card) : claim410_I G P := by
  have hok : PathOK G P j [x0, x1, x2, x3, x4] := hp ▸ L.ok j
  have hj : L.seq j ≠ [] := by rw [hp]; simp
  have hlen : 5 ≤ (L.seq j).length := by rw [hp]; simp
  obtain ⟨h01, h12, h23, h34⟩ : G.Adj x0 x1 ∧ G.Adj x1 x2 ∧ G.Adj x2 x3 ∧ G.Adj x3 x4 := by
    have := hok.chain; simpa [List.isChain_cons_cons] using this
  have hnd := hok.nodup
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    List.nodup_nil, and_true, not_false_eq_true] at hnd
  obtain ⟨⟨n01, n02, n03, n04⟩, ⟨n12, n13, n14⟩, ⟨n23, n24⟩, n34⟩ := hnd
  have hx0 : x0 = P.start j := by simpa using hok.head (by simp)
  have hx4 : x4 = P.finish j := by simpa using hok.last (by simp)
  have hint : ∀ x ∈ [x0, x1, x2, x3, x4], x ≠ x0 → x ≠ x4 → x ∉ terminalFinset P := by
    intro x hx h0 h4 hX
    rcases hok.avoid x hx hX with h | h
    · exact h0 (h.trans hx0.symm)
    · exact h4 (h.trans hx4.symm)
  have hm : ∀ x ∈ [x0, x1, x2, x3, x4], x ∈ L.seq j := fun x hx => hp ▸ hx
  have hX1 : x1 ∉ terminalFinset P := hint x1 (by simp) (Ne.symm n01) n14
  have hX2 : x2 ∉ terminalFinset P := hint x2 (by simp) (Ne.symm n02) n24
  have hX3 : x3 ∉ terminalFinset P := hint x3 (by simp) (Ne.symm n03) n34
  have hm1 : x1 ∈ L.seq j := hm x1 (by simp)
  have hm2 : x2 ∈ L.seq j := hm x2 (by simp)
  have hm3 : x3 ∈ L.seq j := hm x3 (by simp)
  have hT : (L.seq j).toFinset.card ≤ 5 := by
    have := List.toFinset_card_le (L.seq j); rw [hp] at this ⊢; simpa using this
  have hsadj : ∀ x ∈ [x0, x1, x2, x3, x4], G.Adj (term P i b) x := fun x hx => by
    have := claim410_all_adj hT hs5 (List.mem_toFinset.mpr (hm x hx)); simpa using this
  have hs2 := hsadj x2 (by simp)
  have he1 : G.Adj (P.start j) x1 := hx0 ▸ h01
  have he3 : G.Adj (P.finish j) x3 := hx4 ▸ h34.symm
  have hvint : G.Adj v x1 ∨ G.Adj v x2 ∨ G.Adj v x3 := by
    by_contra hcon
    push Not at hcon
    have hsub : G.neighborFinset v ∩ (L.seq j).toFinset ⊆ {x0, x4} := by
      intro z hz
      simp only [Finset.mem_inter, SimpleGraph.mem_neighborFinset, hp, List.mem_toFinset,
        List.mem_cons, List.not_mem_nil, or_false] at hz
      obtain ⟨hvz, hz⟩ := hz
      rcases hz with h | h | h | h | h
      · simp [h]
      · exact absurd (h ▸ hvz) hcon.1
      · exact absurd (h ▸ hvz) hcon.2.1
      · exact absurd (h ▸ hvz) hcon.2.2
      · simp [h]
    obtain ⟨ha, hc⟩ := claim410_both hsub hv2
    have := hC42a L hL v hv j 0 4 x0 x4 (by norm_num) (by simp [hp]) (by simp [hp])
      (by simpa using ha) (by simpa using hc)
    omega
  rcases hvint with hv1 | hv2' | hv3
  · obtain ⟨L', hL', hj', hout, hsub⟩ := claim410_build2 S hA4 hC44 hL hi hj hclb [x1]
      (claim410_mem1 hm1 hX1) (by simp) hv
      (by simp [List.isChain_cons_cons, hsadj x1 (by simp), hv1.symm]) (by simp; omega)
    exact claim410_via S hA4 hC43 hC44 hL hi hj hclb hlen hL' hj' hsub hm2
      (hout x2 hm2 hX2 (by simpa using Ne.symm n12)) hX2 hs2 hm1 hX1 n12 he1 hm3 hX3
      (Ne.symm n23) he3
  · obtain ⟨L', hL', hj', hout, -⟩ := claim410_build2 S hA4 hC44 hL hi hj hclb [x2]
      (claim410_mem1 hm2 hX2) (by simp) hv
      (by simp [List.isChain_cons_cons, hs2, hv2'.symm]) (by simp; omega)
    exact claim410_finish hL' hj' (hout x1 hm1 hX1 (by simpa using n12))
      (hout x3 hm3 hX3 (by simpa using Ne.symm n23)) he1 he3
  · obtain ⟨L', hL', hj', hout, hsub⟩ := claim410_build2 S hA4 hC44 hL hi hj hclb [x3]
      (claim410_mem1 hm3 hX3) (by simp) hv
      (by simp [List.isChain_cons_cons, hsadj x3 (by simp), hv3.symm]) (by simp; omega)
    exact claim410_via S hA4 hC43 hC44 hL hi hj hclb hlen hL' hj' hsub hm2
      (hout x2 hm2 hX2 (by simpa using n23)) hX2 hs2 hm1 hX1 n12 he1 hm3 hX3
      (Ne.symm n23) he3

/-- Case A with `ℓ = 5` (`p_j` has six vertices). -/
theorem claim410_caseA6 (S : Setting G P) (hA4 : ClaimA4 G P) (hC42a : Claim4_2a G P)
    (hC43 : Claim4_3 G P) (hC44 : Claim4_4 G P) {L : PL G P} (hL : L.Minimal) {i : Fin k}
    (hi : L.seq i = []) {b : Bool} (hclb : L.cl i b = ∅) {v : V} (hv : v ∉ L.verts)
    {j : Fin k} {x0 x1 x2 x3 x4 x5 : V} (hp : L.seq j = [x0, x1, x2, x3, x4, x5])
    (hs5 : 5 ≤ (G.neighborFinset (term P i b) ∩ (L.seq j).toFinset).card)
    (hv2 : 2 ≤ (G.neighborFinset v ∩ (L.seq j).toFinset).card) : claim410_I G P := by
  have hok : PathOK G P j [x0, x1, x2, x3, x4, x5] := hp ▸ L.ok j
  have hj : L.seq j ≠ [] := by rw [hp]; simp
  have hlen : 5 ≤ (L.seq j).length := by rw [hp]; simp
  have hlen6 : 6 ≤ (L.seq j).length := by rw [hp]; simp
  obtain ⟨h01, h12, h23, h34, h45⟩ :
      G.Adj x0 x1 ∧ G.Adj x1 x2 ∧ G.Adj x2 x3 ∧ G.Adj x3 x4 ∧ G.Adj x4 x5 := by
    have := hok.chain; simpa [List.isChain_cons_cons] using this
  have hnd := hok.nodup
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    List.nodup_nil, and_true, not_false_eq_true] at hnd
  obtain ⟨⟨n01, n02, n03, n04, n05⟩, ⟨n12, n13, n14, n15⟩, ⟨n23, n24, n25⟩, ⟨n34, n35⟩, n45⟩ :=
    hnd
  have hx0 : x0 = P.start j := by simpa using hok.head (by simp)
  have hx5 : x5 = P.finish j := by simpa using hok.last (by simp)
  have hint : ∀ x ∈ [x0, x1, x2, x3, x4, x5], x ≠ x0 → x ≠ x5 → x ∉ terminalFinset P := by
    intro x hx h0 h5 hX
    rcases hok.avoid x hx hX with h | h
    · exact h0 (h.trans hx0.symm)
    · exact h5 (h.trans hx5.symm)
  have hm : ∀ x ∈ [x0, x1, x2, x3, x4, x5], x ∈ L.seq j := fun x hx => hp ▸ hx
  have hX1 : x1 ∉ terminalFinset P := hint x1 (by simp) (Ne.symm n01) n15
  have hX2 : x2 ∉ terminalFinset P := hint x2 (by simp) (Ne.symm n02) n25
  have hX3 : x3 ∉ terminalFinset P := hint x3 (by simp) (Ne.symm n03) n35
  have hX4 : x4 ∉ terminalFinset P := hint x4 (by simp) (Ne.symm n04) n45
  have hm1 : x1 ∈ L.seq j := hm x1 (by simp)
  have hm2 : x2 ∈ L.seq j := hm x2 (by simp)
  have hm3 : x3 ∈ L.seq j := hm x3 (by simp)
  have hm4 : x4 ∈ L.seq j := hm x4 (by simp)
  have hT : (L.seq j).toFinset.card ≤ 6 := by
    have := List.toFinset_card_le (L.seq j); rw [hp] at this ⊢; simpa using this
  have htwo : ∀ x ∈ [x0, x1, x2, x3, x4, x5], ∀ y ∈ [x0, x1, x2, x3, x4, x5], x ≠ y →
      G.Adj (term P i b) x ∨ G.Adj (term P i b) y := fun x hx y hy hxy => by
    have := claim410_two_adj hT hs5 (List.mem_toFinset.mpr (hm x hx))
      (List.mem_toFinset.mpr (hm y hy)) hxy
    simpa using this
  have he1 : G.Adj (P.start j) x1 := hx0 ▸ h01
  have he4 : G.Adj (P.finish j) x4 := hx5 ▸ h45.symm
  have hvint : G.Adj v x1 ∨ G.Adj v x2 ∨ G.Adj v x3 ∨ G.Adj v x4 := by
    by_contra hcon
    push Not at hcon
    have hsub : G.neighborFinset v ∩ (L.seq j).toFinset ⊆ {x0, x5} := by
      intro z hz
      simp only [Finset.mem_inter, SimpleGraph.mem_neighborFinset, hp, List.mem_toFinset,
        List.mem_cons, List.not_mem_nil, or_false] at hz
      obtain ⟨hvz, hz⟩ := hz
      rcases hz with h | h | h | h | h | h
      · simp [h]
      · exact absurd (h ▸ hvz) hcon.1
      · exact absurd (h ▸ hvz) hcon.2.1
      · exact absurd (h ▸ hvz) hcon.2.2.1
      · exact absurd (h ▸ hvz) hcon.2.2.2
      · simp [h]
    obtain ⟨ha, hc⟩ := claim410_both hsub hv2
    have := hC42a L hL v hv j 0 5 x0 x5 (by norm_num) (by simp [hp]) (by simp [hp])
      (by simpa using ha) (by simpa using hc)
    omega
  -- the two middle vertices `x2, x3`: one of them is adjacent to `s`
  have h23s := htwo x2 (by simp) x3 (by simp) n23
  rcases hvint with hv1 | hv2' | hv3 | hv4
  · -- `v ∼ x1`
    by_cases hs1 : G.Adj (term P i b) x1
    · obtain ⟨L', hL', hj', hout, hsub⟩ := claim410_build2 S hA4 hC44 hL hi hj hclb [x1]
        (claim410_mem1 hm1 hX1) (by simp) hv
        (by simp [List.isChain_cons_cons, hs1, hv1.symm]) (by simp; omega)
      rcases h23s with hs2 | hs3
      · exact claim410_via S hA4 hC43 hC44 hL hi hj hclb hlen hL' hj' hsub hm2
          (hout x2 hm2 hX2 (by simpa using Ne.symm n12)) hX2 hs2 hm1 hX1 n12 he1 hm4 hX4
          (Ne.symm n24) he4
      · exact claim410_via S hA4 hC43 hC44 hL hi hj hclb hlen hL' hj' hsub hm3
          (hout x3 hm3 hX3 (by simpa using Ne.symm n13)) hX3 hs3 hm1 hX1 n13 he1 hm4 hX4
          (Ne.symm n34) he4
    · have hs2 := (htwo x1 (by simp) x2 (by simp) n12).resolve_left hs1
      have hs3 := (htwo x1 (by simp) x3 (by simp) n13).resolve_left hs1
      obtain ⟨L', hL', hj', hout, hsub⟩ := claim410_build2 S hA4 hC44 hL hi hj hclb [x2, x1]
        (claim410_mem2 hm2 hX2 hm1 hX1) (by simp [Ne.symm n12]) hv
        (by simp [List.isChain_cons_cons, hs2, h12.symm, hv1.symm]) (by simp; omega)
      exact claim410_via S hA4 hC43 hC44 hL hi hj hclb hlen hL' hj' hsub hm3
        (hout x3 hm3 hX3 (by simp [Ne.symm n23, Ne.symm n13])) hX3 hs3 hm1 hX1 n13 he1 hm4
        hX4 (Ne.symm n34) he4
  · -- `v ∼ x2`
    by_cases hs2 : G.Adj (term P i b) x2
    · obtain ⟨L', hL', hj', hout, -⟩ := claim410_build2 S hA4 hC44 hL hi hj hclb [x2]
        (claim410_mem1 hm2 hX2) (by simp) hv
        (by simp [List.isChain_cons_cons, hs2, hv2'.symm]) (by simp; omega)
      exact claim410_finish hL' hj' (hout x1 hm1 hX1 (by simpa using n12))
        (hout x4 hm4 hX4 (by simpa using Ne.symm n24)) he1 he4
    · have hs3 := h23s.resolve_left hs2
      obtain ⟨L', hL', hj', hout, -⟩ := claim410_build2 S hA4 hC44 hL hi hj hclb [x3, x2]
        (claim410_mem2 hm3 hX3 hm2 hX2) (by simp [Ne.symm n23]) hv
        (by simp [List.isChain_cons_cons, hs3, h23.symm, hv2'.symm]) (by simp; omega)
      exact claim410_finish hL' hj' (hout x1 hm1 hX1 (by simp [n12, n13]))
        (hout x4 hm4 hX4 (by simp [Ne.symm n24, Ne.symm n34])) he1 he4
  · -- `v ∼ x3`
    by_cases hs3 : G.Adj (term P i b) x3
    · obtain ⟨L', hL', hj', hout, -⟩ := claim410_build2 S hA4 hC44 hL hi hj hclb [x3]
        (claim410_mem1 hm3 hX3) (by simp) hv
        (by simp [List.isChain_cons_cons, hs3, hv3.symm]) (by simp; omega)
      exact claim410_finish hL' hj' (hout x1 hm1 hX1 (by simpa using n13))
        (hout x4 hm4 hX4 (by simpa using Ne.symm n34)) he1 he4
    · have hs2 := h23s.resolve_right hs3
      obtain ⟨L', hL', hj', hout, -⟩ := claim410_build2 S hA4 hC44 hL hi hj hclb [x2, x3]
        (claim410_mem2 hm2 hX2 hm3 hX3) (by simp [n23]) hv
        (by simp [List.isChain_cons_cons, hs2, h23, hv3.symm]) (by simp; omega)
      exact claim410_finish hL' hj' (hout x1 hm1 hX1 (by simp [n12, n13]))
        (hout x4 hm4 hX4 (by simp [Ne.symm n24, Ne.symm n34])) he1 he4
  · -- `v ∼ x4`
    by_cases hs4 : G.Adj (term P i b) x4
    · obtain ⟨L', hL', hj', hout, hsub⟩ := claim410_build2 S hA4 hC44 hL hi hj hclb [x4]
        (claim410_mem1 hm4 hX4) (by simp) hv
        (by simp [List.isChain_cons_cons, hs4, hv4.symm]) (by simp; omega)
      rcases h23s with hs2 | hs3
      · exact claim410_via S hA4 hC43 hC44 hL hi hj hclb hlen hL' hj' hsub hm2
          (hout x2 hm2 hX2 (by simpa using n24)) hX2 hs2 hm1 hX1 n12 he1 hm4 hX4
          (Ne.symm n24) he4
      · exact claim410_via S hA4 hC43 hC44 hL hi hj hclb hlen hL' hj' hsub hm3
          (hout x3 hm3 hX3 (by simpa using n34)) hX3 hs3 hm1 hX1 n13 he1 hm4 hX4
          (Ne.symm n34) he4
    · have hs3 := (htwo x4 (by simp) x3 (by simp) (Ne.symm n34)).resolve_left hs4
      have hs2 := (htwo x4 (by simp) x2 (by simp) (Ne.symm n24)).resolve_left hs4
      obtain ⟨L', hL', hj', hout, hsub⟩ := claim410_build2 S hA4 hC44 hL hi hj hclb [x3, x4]
        (claim410_mem2 hm3 hX3 hm4 hX4) (by simp [n34]) hv
        (by simp [List.isChain_cons_cons, hs3, h34, hv4.symm]) (by simp; omega)
      exact claim410_via S hA4 hC43 hC44 hL hi hj hclb hlen hL' hj' hsub hm2
        (hout x2 hm2 hX2 (by simp [n23, n24])) hX2 hs2 hm1 hX1 n12 he1 hm4
        hX4 (Ne.symm n24) he4

/-- **Case A** of Claim 4.10: some resolved `p_j` with `deg_{V(p_j)}(s) ≥ 5` and
`deg_{V(p_j)}(v) ≥ 2`. -/
theorem claim410_caseA (S : Setting G P) (hA4 : ClaimA4 G P) (hC42a : Claim4_2a G P)
    (hC43 : Claim4_3 G P) (hC44 : Claim4_4 G P) {L : PL G P} (hL : L.Minimal) {i : Fin k}
    (hi : L.seq i = []) {b : Bool} (hclb : L.cl i b = ∅) {v : V} (hv : v ∉ L.verts)
    {j : Fin k}
    (hs5 : 5 ≤ (G.neighborFinset (term P i b) ∩ (L.seq j).toFinset).card)
    (hv2 : 2 ≤ (G.neighborFinset v ∩ (L.seq j).toFinset).card) : claim410_I G P := by
  have h5 : 5 ≤ (L.seq j).length :=
    hs5.trans ((Finset.card_le_card Finset.inter_subset_right).trans
      (List.toFinset_card_le _))
  have h6 := (L.ok j).short
  rcases hp : L.seq j with _ | ⟨x0, _ | ⟨x1, _ | ⟨x2, _ | ⟨x3, _ | ⟨x4, _ | ⟨x5, _ | ⟨x6, l⟩⟩⟩⟩⟩⟩⟩
  all_goals rw [hp] at h5 h6
  all_goals simp at h5 h6
  · exact claim410_caseA5 S hA4 hC42a hC43 hC44 hL hi hclb hv hp hs5 hv2
  · exact claim410_caseA6 S hA4 hC42a hC43 hC44 hL hi hclb hv hp hs5 hv2
  · omega

/-! ## Claim 4.10, Case B -/

/-- **B2** (with fix G5): on a resolved path, `v` has at most two neighbours outside `T̃`. -/
theorem claim410_B2 (hC42b : Claim4_2b G P) (hC45 : Claim4_5 G P) (hC46c : Claim4_6c G P)
    (hF0 : ClaimF0 G P) (hF0ex : ClaimF0exists G P)
    {L0 L : PL G P} {i : Fin k} {b : Bool} (hL : L.Minimal) (hi : L.seq i = [])
    (hRel : Rel i L0 L) (hclb : L.cl i b = ∅) {v : V} (hvcl : v ∈ L.cl i (!b)) (j : Fin k) :
    ((G.neighborFinset v \ L0.tl i (!b)) ∩ (L.seq j).toFinset).card ≤ 2 := by
  classical
  have hv : v ∉ L.verts := not_mem_verts_of_mem_cl hvcl
  obtain ⟨h3, hw⟩ := hC42b L hL v hv j
  have hsub : (G.neighborFinset v \ L0.tl i (!b)) ∩ (L.seq j).toFinset ⊆
      G.neighborFinset v ∩ (L.seq j).toFinset :=
    Finset.inter_subset_inter_right Finset.sdiff_subset
  by_cases hc : (G.neighborFinset v ∩ (L.seq j).toFinset).card = 3
  · obtain ⟨m, hwin, -⟩ := hw hc
    obtain ⟨L', hflip⟩ := hF0ex L v j m hv hwin
    have hm : m < (L.seq j).length := by have := hwin.2.1; omega
    set u2 := (L.seq j)[m] with hu2def
    have hu2 : (L.seq j)[m]? = some u2 := List.getElem?_eq_getElem hm
    have hvu : G.Adj v u2 := hwin.2.2 m (by omega) (by omega) u2 hu2
    have hu2T : u2 ∈ L0.tl i (!b) := by
      obtain ⟨hprop, hnprop⟩ := hC46c L L' v j m i (!b) u2 hL hi hflip hu2 hvcl
      by_cases hp : ∃ w ∈ (L.cl i (!b)).erase v, G.Adj u2 w
      · have h1 := (hprop hp).1
        have hstep : Step i (!b) v L L' := ⟨hL, hi, j, m, hflip, hvcl, u2, hu2, hp⟩
        have hrel : Rel i L0 L' := Relation.ReflTransGen.tail hRel ⟨!b, v, hstep⟩
        exact mem_tl.mpr ⟨L', hrel, by rw [h1]; exact Finset.mem_insert_self _ _⟩
      · exfalso
        have h1 := (hnprop hp).2
        simp only [Bool.not_not] at h1
        rw [hclb] at h1
        obtain ⟨-, -, -, hmin', hi', -⟩ := hF0 L L' v j m i u2 hL hi hflip hu2
        have h45 := hC45 L' hmin' i hi' b (by rw [h1]; simp)
        rw [h1] at h45
        simp at h45
    have hsub2 : (G.neighborFinset v \ L0.tl i (!b)) ∩ (L.seq j).toFinset ⊆
        (G.neighborFinset v ∩ (L.seq j).toFinset).erase u2 := by
      intro x hx
      refine Finset.mem_erase.mpr ⟨?_, hsub hx⟩
      rintro rfl
      simp only [Finset.mem_inter, Finset.mem_sdiff] at hx
      exact hx.1.2 hu2T
    have hmem : u2 ∈ G.neighborFinset v ∩ (L.seq j).toFinset := by
      simp only [Finset.mem_inter, SimpleGraph.mem_neighborFinset, List.mem_toFinset]
      exact ⟨hvu, List.getElem_mem hm⟩
    have := Finset.card_le_card hsub2
    rw [Finset.card_erase_of_mem hmem] at this
    omega
  · have := Finset.card_le_card hsub
    omega

/-- **Case B** of Claim 4.10 (B1–B5, with fixes G5, G6). -/
theorem claim410_caseB (S : Setting G P) (h41 : EgawaKKY.{u}) (hA3 : ClaimA3 G P)
    (hA6cor : ClaimA6cor G P) (hC42b : Claim4_2b G P) (hC44d : Claim4_4d G P)
    (hC45 : Claim4_5 G P) (hC46c : Claim4_6c G P) (hF0 : ClaimF0 G P)
    (hF0ex : ClaimF0exists G P)
    {L0 L : PL G P} {i : Fin k} {b : Bool} (hL : L.Minimal) (hi : L.seq i = [])
    (hRel : Rel i L0 L) (hclAll : ∀ L', Rel i L0 L' → L'.cl i b = ∅)
    {v : V} (hvcl : v ∈ L.cl i (!b)) (hvT : v ∈ L0.tl i (!b))
    (hvmin : ∀ w ∈ L0.tl i (!b), degIn G (L0.tl i (!b)) v ≤ degIn G (L0.tl i (!b)) w)
    (hB : ∀ j, 5 ≤ (G.neighborFinset (term P i b) ∩ (L.seq j).toFinset).card →
      (G.neighborFinset v ∩ (L.seq j).toFinset).card ≤ 1) :
    2 * k ≤ (L0.tl i (!b)).card ∧ KLinked (G.induce ((L0.tl i (!b) : Finset V) : Set V)) k := by
  classical
  set Tt := L0.tl i (!b) with hTt
  set s := term P i b with hs
  have hv : v ∉ L.verts := not_mem_verts_of_mem_cl hvcl
  have hclb : L.cl i b = ∅ := hclAll L hRel
  obtain ⟨-, -, hblk, hblkseq, hsum, -⟩ := hA3 L
  -- heavy blocks
  let H : Fin k → ℕ := fun j =>
    if 5 ≤ (G.neighborFinset s ∩ (L.seq j).toFinset).card then 1 else 0
  have hH1 : ∀ j, H j ≤ 1 := fun j => by simp only [H]; split_ifs <;> omega
  have hblock_res : ∀ j, L.seq j ≠ [] → L.block j = (L.seq j).toFinset := fun j hj => by
    simp [PL.block, hj]
  have hblock_unres : ∀ j, L.seq j = [] → L.block j = {P.start j, P.finish j} := fun j hj => by
    simp [PL.block, hj]
  have hH_unres : ∀ j, L.seq j = [] → H j = 0 := fun j hj => by simp [H, hj]
  -- B1
  have hNs : G.neighborFinset s ⊆ L.verts := by
    intro x hx
    by_contra hxL
    have : x ∈ L.cl i b :=
      nbr_subset_cl _ _ _ (mem_nbr.mpr ⟨(SimpleGraph.mem_neighborFinset _ _ _).mp hx, hxL⟩)
    rw [hclb] at this
    simp at this
  have hc : ∀ j, (G.neighborFinset s ∩ L.block j).card + (if j = i then 4 else 0) ≤
      4 + 2 * H j := by
    intro j
    by_cases hji : j = i
    · subst hji
      obtain ⟨hst, -, -⟩ := hA6cor L hL j hi
      have h0 : G.neighborFinset s ∩ L.block j = ∅ := by
        rw [hblock_unres j hi]
        ext x
        simp only [Finset.mem_inter, SimpleGraph.mem_neighborFinset, Finset.mem_insert,
          Finset.mem_singleton, Finset.notMem_empty, iff_false, not_and]
        intro hx hxe
        rcases hxe with rfl | rfl
        · cases b
          · exact hst hx.symm
          · exact G.ne_of_adj hx rfl
        · cases b
          · exact G.ne_of_adj hx rfl
          · exact hst hx
      rw [h0]; simp
    · simp only [hji, ↓reduceIte, add_zero]
      by_cases hj : L.seq j = []
      · rw [hblock_unres j hj]
        have := (Finset.card_le_card (Finset.inter_subset_right (s₁ := G.neighborFinset s)
          (s₂ := ({P.start j, P.finish j} : Finset V))))
        have h2 := Finset.card_insert_le (P.start j) ({P.finish j} : Finset V)
        simp only [Finset.card_singleton] at h2
        omega
      · rw [hblock_res j hj]
        simp only [H]
        split_ifs with h5
        · have := (hblk j).2
          rw [hblock_res j hj] at this
          have := Finset.card_le_card (Finset.inter_subset_right (s₁ := G.neighborFinset s)
            (s₂ := (L.seq j).toFinset))
          omega
        · omega
  have hdegs : 5 * k ≤ ∑ j, (G.neighborFinset s ∩ L.block j).card := by
    rw [← hsum, Finset.inter_eq_left.mpr hNs, G.card_neighborFinset_eq_degree]
    exact S.hdeg s
  have hsum1 := Finset.sum_le_sum (fun j (_ : j ∈ Finset.univ) => hc j)
  simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, ← Finset.mul_sum]
    at hsum1
  -- B3
  have hNvout : ∀ y, G.Adj v y → y ∉ L.verts → y ∈ Tt := by
    intro y hy hyL
    exact mem_tl.mpr ⟨L, hRel, (hC44d L hL i hi (!b) v hvcl).1 y hy hyL⟩
  have hD : G.neighborFinset v \ Tt ⊆ L.verts := by
    intro y hy
    simp only [Finset.mem_sdiff, SimpleGraph.mem_neighborFinset] at hy
    by_contra hyL
    exact hy.2 (hNvout y hy.1 hyL)
  have hd : ∀ j, ((G.neighborFinset v \ Tt) ∩ L.block j).card + H j ≤ 2 := by
    intro j
    have hsub : (G.neighborFinset v \ Tt) ∩ L.block j ⊆ G.neighborFinset v ∩ L.block j :=
      Finset.inter_subset_inter_right Finset.sdiff_subset
    have hle := Finset.card_le_card hsub
    by_cases hj : L.seq j = []
    · rw [hH_unres j hj]
      have := (hA6cor L hL j hj).2.2 v hv
      omega
    · by_cases h5 : 5 ≤ (G.neighborFinset s ∩ (L.seq j).toFinset).card
      · have := hB j h5
        rw [hblock_res j hj] at hle ⊢
        have hH : H j = 1 := by simp [H, h5]
        omega
      · have hH : H j = 0 := by simp [H, h5]
        rw [hH, hblock_res j hj]
        exact claim410_B2 hC42b hC45 hC46c hF0 hF0ex hL hi hRel hclb hvcl j
  have hsum2 := Finset.sum_le_sum (fun j (_ : j ∈ Finset.univ) => hd j)
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    smul_eq_mul] at hsum2
  rw [← hsum, Finset.inter_eq_left.mpr hD] at hsum2
  have hdegv : 5 * k ≤ (G.neighborFinset v \ Tt).card + degIn G Tt v := by
    unfold degIn
    rw [Finset.card_sdiff_add_card_inter, G.card_neighborFinset_eq_degree]
    exact S.hdeg v
  -- B4
  have hdisj : Disjoint Tt (G.neighborFinset s) := by
    rw [Finset.disjoint_left]
    intro x hx hxs
    obtain ⟨L', hL', hxcl⟩ := mem_tl.mp hx
    have : x ∈ L'.cl i b := nbr_subset_cl _ _ _
      (mem_nbr.mpr ⟨(SimpleGraph.mem_neighborFinset _ _ _).mp hxs,
        not_mem_verts_of_mem_cl hxcl⟩)
    rw [hclAll L' hL'] at this
    simp at this
  have hn : Tt.card + 5 * k ≤ 10 * k := by
    have h1 := Finset.card_union_of_disjoint hdisj
    have h2 := Finset.card_le_univ (Tt ∪ G.neighborFinset s)
    rw [G.card_neighborFinset_eq_degree] at h1
    have := S.hdeg s
    have := S.hord
    omega
  have hvT' : degIn G Tt v + 1 ≤ Tt.card := by
    unfold degIn
    have hsub : G.neighborFinset v ∩ Tt ⊆ Tt.erase v := by
      intro x hx
      simp only [Finset.mem_inter, SimpleGraph.mem_neighborFinset] at hx
      exact Finset.mem_erase.mpr ⟨(G.ne_of_adj hx.1).symm, hx.2⟩
    have := Finset.card_le_card hsub
    rw [Finset.card_erase_of_mem hvT] at this
    have : 0 < Tt.card := Finset.card_pos.mpr ⟨v, hvT⟩
    omega
  have hk := S.hk
  have h3k : 3 * k ≤ Tt.card := by omega
  refine ⟨by omega, ?_⟩
  exact kLinked_induce_of_egawaKKY h41 G Tt k (degIn G Tt v) hk h3k hvmin
    (fun _ => by omega) (fun _ => by omega)

/-! ## Claim 4.10 -/

/-- **Claim 4.10** (blueprint §6, with fixes G2, G5–G7). Step 0 uses 4.7; `T̃` is nonempty
by 4.3a; then Case A (`claim410_caseA`) or Case B (`claim410_caseB`). -/
theorem claim4_10 (S : Setting G P) (h41 : EgawaKKY.{u}) (hA3 : ClaimA3 G P)
    (hA4 : ClaimA4 G P) (hA6cor : ClaimA6cor G P) (hC42a : Claim4_2a G P)
    (hC42b : Claim4_2b G P) (hC43 : Claim4_3 G P) (hC43a : Claim4_3a G P)
    (hC44 : Claim4_4 G P) (hC44d : Claim4_4d G P) (hC45 : Claim4_5 G P)
    (hC46c : Claim4_6c G P) (hC47 : Claim4_7 G P) (hF0 : ClaimF0 G P)
    (hF0ex : ClaimF0exists G P) (hRelInv : ClaimRelInv G P) : Claim4_10 G P := by
  classical
  intro L0 i hL0 hi0
  by_cases hb : ∃ b, L0.tl i b = ∅
  swap
  · -- Step 0: both `S̃` and `T̃` nonempty
    push Not at hb
    left
    have hne : ∀ b, (L0.cl i b).Nonempty := by
      intro b
      obtain ⟨x, hx⟩ := hb b
      obtain ⟨L, hRel, hxL⟩ := mem_tl.mp hx
      have := hC47.1 i L0 L hRel b
      rw [← Finset.card_pos, ← this]
      exact Finset.card_pos.mpr ⟨x, hxL⟩
    exact ⟨L0, i, hL0, hi0, hne true, hne false⟩
  obtain ⟨b, hb⟩ := hb
  have hclAll : ∀ L', Rel i L0 L' → L'.cl i b = ∅ := by
    intro L' hL'
    rw [Finset.eq_empty_iff_forall_notMem]
    intro x hx
    have : x ∈ L0.tl i b := mem_tl.mpr ⟨L', hL', hx⟩
    rw [hb] at this
    simp at this
  -- `T̃` is nonempty (gap G2, via 4.3a)
  have hTne : (L0.tl i (!b)).Nonempty := by
    have h3a := hC43a L0 hL0 i hi0
    have hnb : L0.nbr i b = ∅ := Finset.subset_empty.mp
      ((nbr_subset_cl _ _ _).trans (hclAll L0 Relation.ReflTransGen.refl).subset)
    by_contra hcon
    rw [Finset.not_nonempty_iff_eq_empty] at hcon
    have hnb' : L0.nbr i (!b) = ∅ := Finset.subset_empty.mp
      ((nbr_subset_cl _ _ _).trans ((cl_subset_tl _ _ _).trans hcon.subset))
    cases b <;> simp only [Bool.not_true, Bool.not_false] at hnb' <;> rw [hnb, hnb'] at h3a <;>
      simp at h3a
  obtain ⟨v, hvT, hvmin⟩ :=
    Finset.exists_min_image (L0.tl i (!b)) (degIn G (L0.tl i (!b))) hTne
  obtain ⟨L, hRel, hvcl⟩ := mem_tl.mp hvT
  obtain ⟨hL, hi⟩ := hRelInv i L0 L hL0 hi0 hRel
  have hclb := hclAll L hRel
  have hv := not_mem_verts_of_mem_cl hvcl
  by_cases hA : ∃ j, 5 ≤ (G.neighborFinset (term P i b) ∩ (L.seq j).toFinset).card ∧
      2 ≤ (G.neighborFinset v ∩ (L.seq j).toFinset).card
  · obtain ⟨j, h5, h2⟩ := hA
    left
    exact claim410_caseA S hA4 hC42a hC43 hC44 hL hi hclb hv h5 h2
  · push Not at hA
    right
    exact ⟨!b, claim410_caseB S h41 hA3 hA6cor hC42b hC44d hC45 hC46c hF0 hF0ex hL hi hRel
      hclAll hvcl hvT hvmin (fun j h5 => by have := hA j h5; omega)⟩

end TW16
end HadwigerConstant
