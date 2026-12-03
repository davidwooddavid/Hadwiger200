import HadwigerConstant.NorinSteiner.Vendor.WoodTweaking.TW16Defs

/-!
# Thomas–Wollan Theorem 1.6: infrastructure (T1) and local structure (T2)

Proofs of the claim `Prop`s `ClaimA3`, `ClaimA4`, `ClaimA6`, `ClaimA6cor`, `ClaimA7`,
`ClaimF0exists`, `ClaimF0`, `ClaimFcomm`, `Claim4_2a`, `Claim4_2b`, `Claim4_2d`,
`Claim4_3_0`, `Claim4_3`, `Claim4_3a`, `Claim4_4`, `Claim4_4d`, `Claim4_5` of
`HadwigerConstant/TW16Defs.lean`, following `HadwigerConstant/TW16_blueprint.md` §3–§4.

All theorems take only `S : Setting G P` (when needed): the dependencies among these
claims are discharged directly by the proofs in this file.  Helper lemmas are prefixed
by `local_`.
-/

namespace HadwigerConstant
namespace TW16

open HadwigerLean HadwigerLean.Linkedness

set_option linter.unusedSectionVars false

universe u

variable {V : Type u} [Fintype V] [DecidableEq V]

section Basic

variable {G : SimpleGraph V} [DecidableRel G.Adj] {k : ℕ} {P : IndexedPairs (Fin k) V}

/-! ### Terminals -/

theorem local_start_mem_X (P : IndexedPairs (Fin k) V) (j : Fin k) :
    P.start j ∈ terminalFinset P :=
  (mem_terminalFinset P _).mpr (Or.inl ⟨j, rfl⟩)

theorem local_finish_mem_X (P : IndexedPairs (Fin k) V) (j : Fin k) :
    P.finish j ∈ terminalFinset P :=
  (mem_terminalFinset P _).mpr (Or.inr ⟨j, rfl⟩)

theorem local_start_ne_finish (S : Setting G P) (i j : Fin k) : P.start i ≠ P.finish j := by
  intro h
  by_cases hij : i = j
  · subst hij; exact S.hne i h
  · have hd := Set.disjoint_left.mp (S.hP hij)
    exact hd (show P.start i ∈ P.terminals i by simp [IndexedPairs.terminals])
      (show P.start i ∈ P.terminals j by simp [IndexedPairs.terminals, h])

theorem local_start_inj (S : Setting G P) {i j : Fin k} (h : P.start i = P.start j) : i = j :=
  IndexedPairs.start_injective S.hP h

theorem local_finish_inj (S : Setting G P) {i j : Fin k} (h : P.finish i = P.finish j) :
    i = j :=
  IndexedPairs.finish_injective S.hP h

/-! ### Lists -/

theorem local_nodup_idx {l : List V} (hl : l.Nodup) {a b : ℕ} {x : V}
    (ha : l[a]? = some x) (hb : l[b]? = some x) : a = b := by
  obtain ⟨ha', hax⟩ := List.getElem?_eq_some_iff.mp ha
  obtain ⟨hb', hbx⟩ := List.getElem?_eq_some_iff.mp hb
  exact (hl.getElem_inj_iff).mp (hax.trans hbx.symm)

theorem local_mem_of_getElem? {l : List V} {a : ℕ} {x : V} (h : l[a]? = some x) : x ∈ l := by
  obtain ⟨ha, rfl⟩ := List.getElem?_eq_some_iff.mp h
  exact List.getElem_mem ha

theorem local_lt_of_getElem? {l : List V} {a : ℕ} {x : V} (h : l[a]? = some x) :
    a < l.length := (List.getElem?_eq_some_iff.mp h).1

/-! ### `PathOK` -/

namespace PathOK

variable {j : Fin k} {l : List V}

theorem get0 (h : PathOK G P j l) (hl : l ≠ []) : l[0]? = some (P.start j) := by
  rw [← List.head?_eq_getElem?]; exact h.head hl

theorem getLast' (h : PathOK G P j l) (hl : l ≠ []) :
    l[l.length - 1]? = some (P.finish j) := by
  rw [← List.getLast?_eq_getElem?]; exact h.last hl

theorem start_mem (h : PathOK G P j l) (hl : l ≠ []) : P.start j ∈ l :=
  local_mem_of_getElem? (h.get0 hl)

theorem finish_mem (h : PathOK G P j l) (hl : l ≠ []) : P.finish j ∈ l :=
  local_mem_of_getElem? (h.getLast' hl)

theorem two_le_length (S : Setting G P) (h : PathOK G P j l) (hl : l ≠ []) :
    2 ≤ l.length := by
  have h0 := h.get0 hl
  have h1 := h.getLast' hl
  by_contra hlt
  have : l.length - 1 = 0 := by
    have := List.length_pos_iff.mpr hl
    omega
  rw [this, h0] at h1
  exact S.hne j (Option.some_inj.mp h1)

/-- An internal entry is not a terminal. -/
theorem internal_not_X (h : PathOK G P j l) {m : ℕ} (h1 : 1 ≤ m) (h2 : m + 1 < l.length)
    {x : V} (hx : l[m]? = some x) : x ∉ terminalFinset P := by
  intro hX
  have hl : l ≠ [] := by rintro rfl; simp at h2
  rcases h.avoid x (local_mem_of_getElem? hx) hX with rfl | rfl
  · have := local_nodup_idx h.nodup hx (h.get0 hl); omega
  · have := local_nodup_idx h.nodup hx (h.getLast' hl); omega

/-- A terminal of another pair is not on the list. -/
theorem other_start_not_mem (S : Setting G P) (h : PathOK G P j l) {j' : Fin k} (hj : j' ≠ j) :
    P.start j' ∉ l := by
  intro hm
  rcases h.avoid _ hm (local_start_mem_X P j') with h' | h'
  · exact hj (local_start_inj S h')
  · exact local_start_ne_finish S _ _ h'

theorem other_finish_not_mem (S : Setting G P) (h : PathOK G P j l) {j' : Fin k}
    (hj : j' ≠ j) : P.finish j' ∉ l := by
  intro hm
  rcases h.avoid _ hm (local_finish_mem_X P j') with h' | h'
  · exact local_start_ne_finish S _ _ h'.symm
  · exact hj (local_finish_inj S h')

end PathOK

/-! ### Blocks -/

theorem local_mem_block (L : PL G P) (j : Fin k) (x : V) :
    x ∈ L.block j ↔ x = P.start j ∨ x = P.finish j ∨ x ∈ L.seq j := by
  unfold PL.block
  by_cases h : L.seq j = []
  · simp [h]
  · simp only [h, if_false, List.mem_toFinset]
    constructor
    · intro hx; exact Or.inr (Or.inr hx)
    · rintro (rfl | rfl | hx)
      · exact (L.ok j).start_mem h
      · exact (L.ok j).finish_mem h
      · exact hx

theorem local_block_subset_verts (L : PL G P) (j : Fin k) : L.block j ⊆ L.verts := by
  intro x hx
  rw [PL.mem_verts]
  rcases (local_mem_block L j x).mp hx with rfl | rfl | hx
  · exact Or.inl (local_start_mem_X P j)
  · exact Or.inl (local_finish_mem_X P j)
  · exact Or.inr ⟨j, hx⟩

theorem local_mem_verts_of_mem_seq (L : PL G P) {j : Fin k} {x : V} (hx : x ∈ L.seq j) :
    x ∈ L.verts := PL.mem_verts.mpr (Or.inr ⟨j, hx⟩)

theorem local_X_subset_verts (L : PL G P) {x : V} (hx : x ∈ terminalFinset P) :
    x ∈ L.verts := L.terminalFinset_subset_verts hx

theorem local_block_unres (L : PL G P) {j : Fin k} (h : L.seq j = []) :
    L.block j = {P.start j, P.finish j} := by
  simp [PL.block, h]

theorem local_block_res (L : PL G P) {j : Fin k} (h : L.seq j ≠ []) :
    L.block j = (L.seq j).toFinset := by
  simp [PL.block, h]

theorem local_card_used (L : PL G P) :
    L.used.card = ∑ j, if L.seq j ≠ [] then 1 else 0 := by
  unfold PL.used
  rw [Finset.card_filter]

/-- Two sums of functions agreeing off one point. -/
theorem local_sum_one (f g : Fin k → ℕ) (i : Fin k) (h : ∀ x, x ≠ i → f x = g x) :
    ∑ x, f x + g i = ∑ x, g x + f i := by
  rw [← Finset.add_sum_erase _ f (Finset.mem_univ i),
    ← Finset.add_sum_erase _ g (Finset.mem_univ i),
    Finset.sum_congr rfl (fun x hx => h x (Finset.ne_of_mem_erase hx))]
  ring

/-- Two sums of functions agreeing off two points. -/
theorem local_sum_two (f g : Fin k → ℕ) (i j : Fin k) (hij : i ≠ j)
    (h : ∀ x, x ≠ i → x ≠ j → f x = g x) :
    ∑ x, f x + g i + g j = ∑ x, g x + f i + f j := by
  let f' := Function.update f j (g j)
  have h1 := local_sum_one f f' j (fun x hx => by simp [f', hx])
  have h2 := local_sum_one f' g i (fun x hx => by
    by_cases hxj : x = j
    · subst hxj; simp [f']
    · simp [f', hxj, h x hx hxj])
  have e1 : f' j = g j := by simp [f']
  have e2 : f' i = f i := by simp [f', hij]
  rw [e1] at h1; rw [e2] at h2
  omega

/-! ## A3 -/

theorem claimA3 (S : Setting G P) : ClaimA3 G P := by
  intro L
  have hdisj : ∀ j j', j ≠ j' → Disjoint (L.block j) (L.block j') := by
    intro j j' hjj
    rw [Finset.disjoint_left]
    intro x hx hx'
    rw [local_mem_block] at hx hx'
    rcases hx with rfl | rfl | hx <;> rcases hx' with h' | h' | hx'
    · exact hjj (local_start_inj S h')
    · exact local_start_ne_finish S _ _ h'
    · exact (L.ok j').other_start_not_mem S hjj hx'
    · exact local_start_ne_finish S _ _ h'.symm
    · exact hjj (local_finish_inj S h')
    · exact (L.ok j').other_finish_not_mem S hjj hx'
    · subst h'; exact (L.ok j).other_start_not_mem S (Ne.symm hjj) hx
    · subst h'; exact (L.ok j).other_finish_not_mem S (Ne.symm hjj) hx
    · exact L.disj j j' hjj x hx hx'
  have hunion : L.verts = Finset.univ.biUnion L.block := by
    ext x
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and]
    constructor
    · intro hx
      rcases PL.mem_verts.mp hx with hX | ⟨j, hj⟩
      · rcases (mem_terminalFinset P x).mp hX with ⟨j, rfl⟩ | ⟨j, rfl⟩
        · exact ⟨j, (local_mem_block L j _).mpr (Or.inl rfl)⟩
        · exact ⟨j, (local_mem_block L j _).mpr (Or.inr (Or.inl rfl))⟩
      · exact ⟨j, (local_mem_block L j _).mpr (Or.inr (Or.inr hj))⟩
    · rintro ⟨j, hj⟩
      exact local_block_subset_verts L j hj
  have hcardres : ∀ j, L.seq j ≠ [] → (L.block j).card = (L.seq j).length := by
    intro j hj
    rw [local_block_res L hj, List.toFinset_card_of_nodup (L.ok j).nodup]
  have hcard2 : ∀ j, L.seq j = [] → (L.block j).card = 2 := by
    intro j hj
    rw [local_block_unres L hj, Finset.card_pair (S.hne j)]
  have hsum : ∀ A : Finset V, (A ∩ L.verts).card = ∑ j, (A ∩ L.block j).card := by
    intro A
    rw [hunion, Finset.inter_biUnion, Finset.card_biUnion]
    intro j _ j' _ hjj
    exact Disjoint.mono Finset.inter_subset_right Finset.inter_subset_right (hdisj j j' hjj)
  refine ⟨hdisj, hunion, ?_, hcardres, hsum, ?_⟩
  · intro j
    by_cases hj : L.seq j = []
    · rw [hcard2 j hj]; omega
    · rw [hcardres j hj]
      exact ⟨(L.ok j).two_le_length S hj, (L.ok j).short⟩
  · have hv : L.verts.card = ∑ j, (L.block j).card := by
      have := hsum L.verts
      rw [Finset.inter_self] at this
      rw [this]
      refine Finset.sum_congr rfl (fun j _ => ?_)
      rw [Finset.inter_eq_right.mpr (local_block_subset_verts L j)]
    rw [hv, local_card_used, ← Finset.sum_add_distrib, PL.totLen]
    have : ∀ j, (L.block j).card + (if L.seq j ≠ [] then 1 else 0) =
        2 + ((L.seq j).length - 1) := by
      intro j
      by_cases hj : L.seq j = []
      · simp [hj, hcard2 j hj]
      · have := (L.ok j).two_le_length S hj
        simp only [hj, ne_eq, not_false_eq_true, if_true, hcardres j hj]
        omega
    rw [Finset.sum_congr rfl (fun j _ => this j), Finset.sum_add_distrib]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    ring

/-! ## A4 -/

/-- The replaced partial linkage of A4. -/
def local_replace (L : PL G P) (J : Finset (Fin k)) (q : Fin k → List V)
    (hq : ∀ j ∈ J, PathOK G P j (q j))
    (hqq : ∀ j ∈ J, ∀ j' ∈ J, j ≠ j' → ∀ x ∈ q j, x ∉ q j')
    (hqL : ∀ j ∈ J, ∀ j' ∉ J, ∀ x ∈ q j, x ∉ L.seq j') : PL G P where
  seq := fun j => if j ∈ J then q j else L.seq j
  ok := fun j => by
    by_cases h : j ∈ J
    · simp only [h, if_true]; exact hq j h
    · simp only [h, if_false]; exact L.ok j
  disj := by
    intro j j' hjj x hx hx'
    by_cases h : j ∈ J <;> by_cases h' : j' ∈ J <;> simp only [h, h', if_true, if_false] at hx hx'
    · exact hqq j h j' h' hjj x hx hx'
    · exact hqL j h j' h' x hx hx'
    · exact hqL j' h' j h x hx' hx
    · exact L.disj j j' hjj x hx hx'

@[simp] theorem local_replace_seq (L : PL G P) (J : Finset (Fin k)) (q : Fin k → List V)
    (hq hqq hqL) (j : Fin k) :
    (local_replace L J q hq hqq hqL).seq j = if j ∈ J then q j else L.seq j := rfl

theorem claimA4 : ClaimA4 G P := by
  intro L J q hq hqq hqL
  exact ⟨local_replace L J q hq hqq hqL, rfl⟩

/-! ## A6, A6cor -/

theorem claimA6 (S : Setting G P) : ClaimA6 G P := by
  intro L hL j hj w hw hsupp
  set q := w.bypass.support with hqdef
  have hqsub : ∀ x ∈ q, x ∉ L.verts ∨ x = P.start j ∨ x = P.finish j :=
    fun x hx => hsupp x (w.support_bypass_subset_support hx)
  have hqne : q ≠ [] := by simp [hqdef]
  have hok : PathOK G P j q := by
    refine ⟨w.bypass.isChain_adj_support, w.bypass_isPath.support_nodup, ?_, ?_, ?_, ?_⟩
    · intro _
      rw [hqdef, ← SimpleGraph.Walk.cons_tail_support]; rfl
    · intro hne
      rw [List.getLast?_eq_some_getLast hne]
      exact congrArg some (w.bypass.getLast_support)
    · rw [hqdef, SimpleGraph.Walk.length_support]
      have := w.length_bypass_le_length
      omega
    · intro x hx hX
      rcases hqsub x hx with h | h
      · exact absurd (local_X_subset_verts L hX) h
      · exact h
  let L' := local_replace L {j} (fun _ => q) (by simpa using hok) (by simp)
    (by
      intro j1 hj1 j' hj' x hx hx'
      rw [Finset.mem_singleton] at hj1 hj'
      subst hj1
      rcases hqsub x hx with h | rfl | rfl
      · exact h (local_mem_verts_of_mem_seq L hx')
      · exact (L.ok j').other_start_not_mem S (Ne.symm hj') hx'
      · exact (L.ok j').other_finish_not_mem S (Ne.symm hj') hx')
  have hsub : insert j L.used ⊆ L'.used := by
    intro x hx
    simp only [PL.used, Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    simp only [L', local_replace_seq, Finset.mem_singleton]
    rcases hx with rfl | hx
    · simpa using hqne
    · by_cases hxj : x = j
      · simpa [hxj] using hqne
      · simpa [hxj] using hx
  have hjU : j ∉ L.used := by simp [PL.used, hj]
  have := Finset.card_le_card hsub
  rw [Finset.card_insert_of_notMem hjU] at this
  have := hL.used_card_le L'
  omega

theorem claimA6cor (S : Setting G P) : ClaimA6cor G P := by
  intro L hL j hj
  have hA6 := claimA6 S L hL j hj
  have hs : P.start j ∈ L.verts := local_X_subset_verts L (local_start_mem_X P j)
  have ht : P.finish j ∈ L.verts := local_X_subset_verts L (local_finish_mem_X P j)
  refine ⟨?_, ?_, ?_⟩
  · intro hadj
    refine hA6 (SimpleGraph.Walk.cons hadj SimpleGraph.Walk.nil) (by simp) ?_
    intro x hx
    simp at hx
    rcases hx with rfl | rfl <;> simp
  · rw [Finset.disjoint_left]
    intro x hx hx'
    rw [PL.mem_nbr] at hx hx'
    refine hA6 (SimpleGraph.Walk.cons hx.1 (SimpleGraph.Walk.cons hx'.1.symm
      SimpleGraph.Walk.nil)) (by simp) ?_
    intro y hy
    simp at hy
    rcases hy with rfl | rfl | rfl
    · simp
    · exact Or.inl hx.2
    · simp
  · intro v hv
    rw [local_block_unres L hj]
    by_contra hlt
    push Not at hlt
    have h2 : {P.start j, P.finish j} ⊆ G.neighborFinset v := by
      have hle := Finset.card_le_card (Finset.inter_subset_right (s₁ := G.neighborFinset v)
        (s₂ := {P.start j, P.finish j}))
      have heq : G.neighborFinset v ∩ {P.start j, P.finish j} = {P.start j, P.finish j} := by
        apply Finset.eq_of_subset_of_card_le Finset.inter_subset_right
        rw [Finset.card_pair (S.hne j)]; omega
      rw [← heq]; exact Finset.inter_subset_left
    have ha : G.Adj v (P.start j) := (SimpleGraph.mem_neighborFinset _ _ _).mp (h2 (by simp))
    have hb : G.Adj v (P.finish j) := (SimpleGraph.mem_neighborFinset _ _ _).mp (h2 (by simp))
    refine hA6 (SimpleGraph.Walk.cons ha.symm (SimpleGraph.Walk.cons hb
      SimpleGraph.Walk.nil)) (by simp) ?_
    intro y hy
    simp at hy
    rcases hy with rfl | rfl | rfl
    · simp
    · exact Or.inl hv
    · simp

/-! ## A7 -/

theorem claimA7 : ClaimA7 G P := by
  intro L i b x hx
  rcases PL.mem_cl.mp hx with ⟨hxV, hx | ⟨y, hy, hxy⟩⟩
  · have h := PL.mem_nbr.mp hx
    refine ⟨SimpleGraph.Walk.cons h.1 SimpleGraph.Walk.nil, by simp, ?_⟩
    intro z hz
    simp at hz
    rcases hz with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr hxV
  · have h := PL.mem_nbr.mp hy
    refine ⟨SimpleGraph.Walk.cons h.1 (SimpleGraph.Walk.cons hxy.symm SimpleGraph.Walk.nil),
      by simp, ?_⟩
    intro z hz
    simp at hz
    rcases hz with rfl | rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr h.2
    · exact Or.inr hxV

end Basic

section Flips

variable {G : SimpleGraph V} [DecidableRel G.Adj] {k : ℕ} {P : IndexedPairs (Fin k) V}

/-! ## Flips: list-level lemmas -/

theorem local_chain_adj {l : List V} (hl : l.IsChain G.Adj) {a : ℕ} {x y : V}
    (hx : l[a]? = some x) (hy : l[a + 1]? = some y) : G.Adj x y := by
  obtain ⟨ha, rfl⟩ := List.getElem?_eq_some_iff.mp hx
  obtain ⟨hb, rfl⟩ := List.getElem?_eq_some_iff.mp hy
  exact List.isChain_iff_getElem.mp hl a hb

theorem local_mem_set_of_ne {l : List V} {m : ℕ} {v x : V} (_hl : l.Nodup) (_hm : m < l.length)
    (hx : x ∈ l) (hne : l[m]? ≠ some x) : x ∈ l.set m v := by
  obtain ⟨n, hn, rfl⟩ := List.mem_iff_getElem.mp hx
  have hnm : m ≠ n := by
    rintro rfl; exact hne (List.getElem?_eq_getElem hn)
  rw [List.mem_iff_getElem]
  refine ⟨n, by simpa using hn, ?_⟩
  rw [List.getElem_set]; simp [hnm]

theorem local_ne_of_mem_set {l : List V} {m : ℕ} {v x : V} (hl : l.Nodup)
    (hx : x ∈ l.set m v) (hxv : x ≠ v) : l[m]? ≠ some x := by
  intro hm
  obtain ⟨n, hn, hnx⟩ := List.mem_iff_getElem.mp hx
  rw [List.getElem_set] at hnx
  split_ifs at hnx with h
  · exact hxv hnx.symm
  · have hn' : n < l.length := by simpa using hn
    have := local_nodup_idx hl hm (List.getElem?_eq_some_iff.mpr ⟨hn', hnx⟩)
    exact h this

/-- `PathOK` is preserved by setting an internal position to a new non-terminal vertex
adjacent to the two neighbouring entries. -/
theorem local_set_PathOK {j : Fin k} {l : List V} (h : PathOK G P j l) {v : V} {m : ℕ}
    (hv : v ∉ l) (hvX : v ∉ terminalFinset P) (h1 : 1 ≤ m) (h2 : m + 1 < l.length)
    (hadj : ∀ c, m ≤ c + 1 → c ≤ m + 1 → ∀ x, l[c]? = some x → G.Adj v x) :
    PathOK G P j (l.set m v) := by
  have hl : l ≠ [] := by rintro rfl; simp at h2
  refine ⟨?_, h.nodup.set hv, ?_, ?_, ?_, ?_⟩
  · rw [List.isChain_iff_getElem]
    intro n hn
    have hn' : n + 1 < l.length := by simpa using hn
    simp only [List.getElem_set]
    by_cases hmn : m = n
    · subst hmn
      simp only [if_true, show ¬ (m = m + 1) by omega, if_false]
      exact hadj (m + 1) (by omega) le_rfl _ (List.getElem?_eq_getElem hn')
    · by_cases hmn' : m = n + 1
      · subst hmn'
        simp only [show ¬ (n + 1 = n) by omega, if_false, if_true]
        exact (hadj n (by omega) (by omega) _ (List.getElem?_eq_getElem (by omega))).symm
      · simp only [hmn, hmn', if_false]
        exact List.isChain_iff_getElem.mp h.chain n hn'
  · intro _
    rw [List.head?_eq_getElem?, List.getElem?_set_ne (by omega), ← List.head?_eq_getElem?]
    exact h.head hl
  · intro _
    rw [List.getLast?_eq_getElem?, List.length_set, List.getElem?_set_ne (by omega),
      ← List.getLast?_eq_getElem?]
    exact h.last hl
  · rw [List.length_set]; exact h.short
  · intro x hx hX
    rcases List.mem_or_eq_of_mem_set hx with hx | rfl
    · exact h.avoid x hx hX
    · exact absurd hX hvX

/-- The `v`-flip of `L` at `(j, m)` (F0, existence). -/
def local_flip (L : PL G P) (v : V) (j : Fin k) (m : ℕ) (hv : v ∉ L.verts)
    (hw : L.Window v j m) : PL G P :=
  local_replace L {j} (fun _ => (L.seq j).set m v)
    (by
      intro j' hj'
      rw [Finset.mem_singleton] at hj'; subst hj'
      exact local_set_PathOK (L.ok j') (fun h => hv (local_mem_verts_of_mem_seq L h))
        (fun h => hv (local_X_subset_verts L h)) hw.1 hw.2.1 hw.2.2)
    (by
      intro j1 hj1 j2 hj2 hne
      rw [Finset.mem_singleton] at hj1 hj2; exact absurd (hj1.trans hj2.symm) hne)
    (by
      intro j1 hj1 j' hj' x hx hx'
      rw [Finset.mem_singleton] at hj1 hj'; subst hj1
      rcases List.mem_or_eq_of_mem_set hx with hx | rfl
      · exact L.disj j1 j' (Ne.symm hj') x hx hx'
      · exact hv (local_mem_verts_of_mem_seq L hx'))

theorem local_flip_isFlip (L : PL G P) (v : V) (j : Fin k) (m : ℕ) (hv : v ∉ L.verts)
    (hw : L.Window v j m) : L.IsFlip (local_flip L v j m hv hw) v j m := by
  refine ⟨hv, hw, ?_⟩
  funext j'
  simp only [local_flip, local_replace_seq, Finset.mem_singleton, Function.update_apply]

theorem claimF0exists : ClaimF0exists G P := by
  intro L v j m hv hw
  exact ⟨_, local_flip_isFlip L v j m hv hw⟩

section IsFlipAPI

variable {L L' : PL G P} {v : V} {j : Fin k} {m : ℕ}

theorem local_flip_seq_self (h : L.IsFlip L' v j m) : L'.seq j = (L.seq j).set m v := by
  rw [h.seq_eq]; simp

theorem local_flip_seq_ne (h : L.IsFlip L' v j m) {j' : Fin k} (hj : j' ≠ j) :
    L'.seq j' = L.seq j' := by
  rw [h.seq_eq]; simp [hj]

theorem local_flip_length (h : L.IsFlip L' v j m) (j' : Fin k) :
    (L'.seq j').length = (L.seq j').length := by
  by_cases hj : j' = j
  · subst hj; rw [local_flip_seq_self h, List.length_set]
  · rw [local_flip_seq_ne h hj]

theorem local_flip_getElem? (h : L.IsFlip L' v j m) (j' : Fin k) (c : ℕ)
    (hc : ¬ (j' = j ∧ c = m)) : (L'.seq j')[c]? = (L.seq j')[c]? := by
  by_cases hj : j' = j
  · subst hj
    rw [local_flip_seq_self h, List.getElem?_set_ne]
    intro hm; exact hc ⟨rfl, hm.symm⟩
  · rw [local_flip_seq_ne h hj]

theorem local_flip_getElem?_self (h : L.IsFlip L' v j m) : (L'.seq j)[m]? = some v := by
  rw [local_flip_seq_self h, List.getElem?_set_self (by have := h.window.2.1; omega)]

theorem local_flip_exists_mid (h : L.IsFlip L' v j m) : ∃ u₂, (L.seq j)[m]? = some u₂ :=
  ⟨_, List.getElem?_eq_getElem (by have := h.window.2.1; omega)⟩

theorem local_flip_mid_not_X (h : L.IsFlip L' v j m) {u₂ : V} (hu : (L.seq j)[m]? = some u₂) :
    u₂ ∉ terminalFinset P :=
  (L.ok j).internal_not_X h.window.1 h.window.2.1 hu

theorem local_flip_verts (h : L.IsFlip L' v j m) {u₂ : V} (hu : (L.seq j)[m]? = some u₂) :
    L'.verts = insert v (L.verts.erase u₂) := by
  have huX := local_flip_mid_not_X h hu
  have hum : u₂ ∈ L.seq j := local_mem_of_getElem? hu
  have hm : m < (L.seq j).length := local_lt_of_getElem? hu
  ext x
  simp only [Finset.mem_insert, Finset.mem_erase, PL.mem_verts]
  constructor
  · rintro (hX | ⟨j', hj'⟩)
    · exact Or.inr ⟨fun h => huX (h ▸ hX), Or.inl hX⟩
    · by_cases hjj : j' = j
      · subst hjj
        rw [local_flip_seq_self h] at hj'
        by_cases hxv : x = v
        · exact Or.inl hxv
        · refine Or.inr ⟨?_, Or.inr ⟨j', (List.mem_or_eq_of_mem_set hj').resolve_right hxv⟩⟩
          rintro rfl
          exact local_ne_of_mem_set (L.ok j').nodup hj' hxv hu
      · rw [local_flip_seq_ne h hjj] at hj'
        refine Or.inr ⟨?_, Or.inr ⟨j', hj'⟩⟩
        rintro rfl
        exact L.disj j j' (Ne.symm hjj) _ hum hj'
  · rintro (rfl | ⟨hxu, hX | ⟨j', hj'⟩⟩)
    · refine Or.inr ⟨j, ?_⟩
      rw [local_flip_seq_self h]; exact List.mem_set hm _
    · exact Or.inl hX
    · refine Or.inr ⟨j', ?_⟩
      by_cases hjj : j' = j
      · subst hjj
        rw [local_flip_seq_self h]
        exact local_mem_set_of_ne (L.ok j').nodup hm hj' (fun e => hxu (Option.some_inj.mp
          (hu.symm.trans e)).symm)
      · rw [local_flip_seq_ne h hjj]; exact hj'

theorem local_flip_used (h : L.IsFlip L' v j m) : L'.used = L.used := by
  ext j'
  simp only [PL.used, Finset.mem_filter, Finset.mem_univ, true_and, ne_eq,
    ← List.length_pos_iff, local_flip_length h]

theorem local_flip_totLen (h : L.IsFlip L' v j m) : L'.totLen = L.totLen := by
  unfold PL.totLen
  exact Finset.sum_congr rfl (fun j' _ => by rw [local_flip_length h])

theorem local_flip_ne_unres (h : L.IsFlip L' v j m) {i : Fin k} (hi : L.seq i = []) :
    j ≠ i := by
  rintro rfl
  have := h.window.2.1
  rw [hi] at this; simp at this

theorem local_flip_back (h : L.IsFlip L' v j m) {u₂ : V} (hu : (L.seq j)[m]? = some u₂) :
    L'.IsFlip L u₂ j m := by
  have hm : m < (L.seq j).length := local_lt_of_getElem? hu
  have hver := local_flip_verts h hu
  have huV : u₂ ∈ L.verts := local_mem_verts_of_mem_seq L (local_mem_of_getElem? hu)
  have huv : u₂ ≠ v := fun e => h.out (e ▸ huV)
  refine ⟨?_, ⟨h.window.1, by rw [local_flip_length h]; exact h.window.2.1, ?_⟩, ?_⟩
  · rw [hver]; simp [huv]
  · intro c hc1 hc2 x hx
    by_cases hcm : c = m
    · subst hcm
      rw [local_flip_getElem?_self h] at hx
      cases hx
      exact (h.window.2.2 c (by omega) (by omega) u₂ hu).symm
    · rw [local_flip_getElem? h j c (fun e => hcm e.2)] at hx
      have hch := (L.ok j).chain
      rcases (show c + 1 = m ∨ c = m + 1 by omega) with e | e
      · subst e; exact (local_chain_adj hch hx hu).symm
      · subst e; exact local_chain_adj hch hu hx
  · funext j'
    by_cases hjj : j' = j
    · subst hjj
      rw [Function.update_self, local_flip_seq_self h, List.set_set]
      obtain ⟨_, hu'⟩ := List.getElem?_eq_some_iff.mp hu
      conv_lhs => rw [← List.set_getElem_self hm]
      rw [hu']
    · rw [Function.update_of_ne hjj, local_flip_seq_ne h hjj]

end IsFlipAPI

/-! ## F0 -/

theorem claimF0 : ClaimF0 G P := by
  intro L L' v j m i u₂ hL hi h hu
  have hU := local_flip_used h
  have hT := local_flip_totLen h
  have hver := local_flip_verts h hu
  have huV : u₂ ∈ L.verts := local_mem_verts_of_mem_seq L (local_mem_of_getElem? hu)
  have huv : u₂ ≠ v := fun e => h.out (e ▸ huV)
  have hji := local_flip_ne_unres h hi
  refine ⟨hU, hT, hver, (claimA5 L L' hL (by rw [hU]) hT.le).1, ?_, hji, ?_,
    local_flip_mid_not_X h hu, local_flip_back h hu⟩
  · rw [local_flip_seq_ne h (Ne.symm hji)]; exact hi
  · rw [hver]; simp [huv]

/-! ## F-comm -/

theorem claimFcomm : ClaimFcomm G P := by
  intro L L₁ L₂ v₁ v₂ j₁ j₂ m₁ m₂ h1 h2 hbase hv2
  have hm1 : m₁ < (L.seq j₁).length := by have := h1.window.2.1; omega
  have hsep : j₁ = j₂ → m₁ + 2 ≤ m₂ ∨ m₂ + 2 ≤ m₁ := by
    rintro rfl
    by_contra hc
    exact hbase m₁ (by omega) (by omega) (local_flip_getElem?_self h1)
  refine ⟨hsep, ?_⟩
  obtain ⟨u₁, hu₁⟩ := local_flip_exists_mid h1
  have hver1 := local_flip_verts h1 hu₁
  -- the base of the second flip is the same in `L`
  have hsame : ∀ c, m₂ ≤ c + 1 → c ≤ m₂ + 1 → (L₁.seq j₂)[c]? = (L.seq j₂)[c]? := by
    intro c hc1 hc2
    apply local_flip_getElem? h1 j₂ c
    rintro ⟨rfl, rfl⟩
    exact hbase c hc1 hc2 (local_flip_getElem?_self h1)
  have hv2L : v₂ ∉ L.verts := by
    intro hv
    apply h2.out
    rw [hver1]
    refine Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨?_, hv⟩)
    rintro rfl; exact hv2 hu₁
  have hw2 : L.Window v₂ j₂ m₂ := by
    refine ⟨h2.window.1, by rw [← local_flip_length h1]; exact h2.window.2.1, ?_⟩
    intro c hc1 hc2 x hx
    exact h2.window.2.2 c hc1 hc2 x (by rw [hsame c hc1 hc2]; exact hx)
  let L₁' := local_flip L v₂ j₂ m₂ hv2L hw2
  have h1' : L.IsFlip L₁' v₂ j₂ m₂ := local_flip_isFlip L v₂ j₂ m₂ hv2L hw2
  refine ⟨L₁', h1', ?_, ?_, ?_⟩
  · -- `v₁ ∉ V(L₁')`
    obtain ⟨u', hu'⟩ := local_flip_exists_mid h1'
    rw [local_flip_verts h1' hu']
    have hv1L₁ : v₁ ∈ L₁.verts :=
      local_mem_verts_of_mem_seq L₁ (local_mem_of_getElem? (local_flip_getElem?_self h1))
    have hne : v₁ ≠ v₂ := fun e => h2.out (e ▸ hv1L₁)
    simp only [Finset.mem_insert, Finset.mem_erase, not_or, not_and]
    exact ⟨hne, fun _ => h1.out⟩
  · refine ⟨h1.window.1, by rw [local_flip_length h1']; exact h1.window.2.1, ?_⟩
    intro c hc1 hc2 x hx
    have : (L₁'.seq j₁)[c]? = (L.seq j₁)[c]? := by
      apply local_flip_getElem? h1' j₁ c
      rintro ⟨rfl, rfl⟩
      rcases hsep rfl with h | h <;> omega
    exact h1.window.2.2 c hc1 hc2 x (this ▸ hx)
  · rw [h2.seq_eq, h1.seq_eq, h1'.seq_eq]
    funext x
    by_cases hx1 : x = j₁ <;> by_cases hx2 : x = j₂
    · subst hx1; subst hx2
      simp only [Function.update_self]
      exact List.set_comm _ _ (by rcases hsep rfl with h | h <;> omega)
    · subst hx1
      simp [Function.update_apply, hx2]
    · subst hx2
      simp [Function.update_apply, hx1]
    · simp [Function.update_apply, hx1, hx2]

end Flips

section Local

variable {G : SimpleGraph V} [DecidableRel G.Adj] {k : ℕ} {P : IndexedPairs (Fin k) V}

/-! ## Bookkeeping for replacements -/

theorem local_tot_one {L L' : PL G P} (j : Fin k) (h : ∀ x, x ≠ j → L'.seq x = L.seq x) :
    L'.totLen + ((L.seq j).length - 1) = L.totLen + ((L'.seq j).length - 1) := by
  unfold PL.totLen
  exact local_sum_one (fun x => (L'.seq x).length - 1) (fun x => (L.seq x).length - 1) j
    (fun x hx => by simp [h x hx])

theorem local_used_one {L L' : PL G P} (j : Fin k) (h : ∀ x, x ≠ j → L'.seq x = L.seq x) :
    L'.used.card + (if L.seq j ≠ [] then 1 else 0) =
      L.used.card + (if L'.seq j ≠ [] then 1 else 0) := by
  rw [local_card_used, local_card_used]
  exact local_sum_one (fun x => if L'.seq x ≠ [] then 1 else 0)
    (fun x => if L.seq x ≠ [] then 1 else 0) j (fun x hx => by simp [h x hx])

theorem local_tot_two {L L' : PL G P} (i j : Fin k) (hij : i ≠ j)
    (h : ∀ x, x ≠ i → x ≠ j → L'.seq x = L.seq x) :
    L'.totLen + ((L.seq i).length - 1) + ((L.seq j).length - 1) =
      L.totLen + ((L'.seq i).length - 1) + ((L'.seq j).length - 1) := by
  unfold PL.totLen
  exact local_sum_two (fun x => (L'.seq x).length - 1) (fun x => (L.seq x).length - 1) i j hij
    (fun x hx hx' => by simp [h x hx hx'])

theorem local_used_two {L L' : PL G P} (i j : Fin k) (hij : i ≠ j)
    (h : ∀ x, x ≠ i → x ≠ j → L'.seq x = L.seq x) :
    L'.used.card + (if L.seq i ≠ [] then 1 else 0) + (if L.seq j ≠ [] then 1 else 0) =
      L.used.card + (if L'.seq i ≠ [] then 1 else 0) + (if L'.seq j ≠ [] then 1 else 0) := by
  rw [local_card_used, local_card_used]
  exact local_sum_two (fun x => if L'.seq x ≠ [] then 1 else 0)
    (fun x => if L.seq x ≠ [] then 1 else 0) i j hij (fun x hx hx' => by simp [h x hx hx'])

/-! ## Claim 4.2 -/

theorem claim4_2a : Claim4_2a G P := by
  intro L hL v hv j a b x y hab hx hy hvx hvy
  by_contra hfar
  push Not at hfar
  set l := L.seq j with hldef
  have hok : PathOK G P j l := L.ok j
  have hb : b < l.length := local_lt_of_getElem? hy
  have hvl : v ∉ l := fun h => hv (local_mem_verts_of_mem_seq L h)
  have hvX : v ∉ terminalFinset P := fun h => hv (local_X_subset_verts L h)
  have hl : l ≠ [] := by intro h; rw [h] at hb; simp at hb
  set q := l.take (a + 1) ++ v :: l.drop b with hqdef
  have hdrop : l.drop b = l[b] :: l.drop (b + 1) := List.drop_eq_getElem_cons hb
  have hlb : l[b] = y := (List.getElem?_eq_some_iff.mp hy).2
  have hqlen : q.length = a + 2 + (l.length - b) := by
    simp [hqdef, List.length_take, List.length_drop]; omega
  have hmemq : ∀ z ∈ q, z ∈ l ∨ z = v := by
    intro z hz
    simp only [hqdef, List.mem_append, List.mem_cons] at hz
    rcases hz with hz | rfl | hz
    · exact Or.inl (List.mem_of_mem_take hz)
    · exact Or.inr rfl
    · exact Or.inl (List.mem_of_mem_drop hz)
  have hqok : PathOK G P j q := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hqdef, List.isChain_append]
      refine ⟨hok.chain.take _, ?_, ?_⟩
      · rw [List.isChain_cons]
        refine ⟨?_, hok.chain.drop _⟩
        intro z hz
        rw [hdrop] at hz
        simp only [List.head?_cons, Option.mem_def, Option.some_inj] at hz
        rw [← hz, hlb]; exact hvy
      · intro z hz w hw
        rw [List.getLast?_take] at hz
        simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, if_false,
          Nat.add_sub_cancel, hx, Option.some_or, Option.mem_def, Option.some_inj] at hz
        simp only [List.head?_cons, Option.mem_def, Option.some_inj] at hw
        rw [← hz, ← hw]; exact hvx.symm
    · rw [hqdef, List.nodup_append, List.nodup_cons]
      refine ⟨hok.nodup.sublist (List.take_sublist _ _),
        ⟨fun h => hvl (List.mem_of_mem_drop h), hok.nodup.sublist (List.drop_sublist _ _)⟩, ?_⟩
      intro z hz w hw hzw
      subst hzw
      simp only [List.mem_cons] at hw
      rcases hw with rfl | hw
      · exact hvl (List.mem_of_mem_take hz)
      · exact List.disjoint_take_drop hok.nodup (by omega) hz hw
    · intro _
      rw [hqdef, List.head?_append, List.head?_take]
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, if_false]
      rw [hok.head hl]; rfl
    · intro _
      rw [hqdef, List.getLast?_append, List.getLast?_cons, List.getLast?_drop]
      simp [show ¬ l.length ≤ b by omega, hok.last hl]
    · rw [hqlen]; have := hok.short; omega
    · intro z hz hX
      rcases hmemq z hz with hz | rfl
      · exact hok.avoid z hz hX
      · exact absurd hX hvX
  let L' := local_replace L {j} (fun _ => q) (by simpa using hqok) (by simp)
    (by
      intro j1 hj1 j' hj' z hz hz'
      rw [Finset.mem_singleton] at hj1 hj'; subst hj1
      rcases hmemq z hz with hz | rfl
      · exact L.disj _ j' (Ne.symm hj') z hz hz'
      · exact hv (local_mem_verts_of_mem_seq L hz'))
  have hagree : ∀ x, x ≠ j → L'.seq x = L.seq x := fun x hx => by simp [L', hx]
  have hL'j : L'.seq j = q := by simp [L']
  have hU := local_used_one j hagree
  have hT := local_tot_one j hagree
  have hqne : q ≠ [] := by simp [hqdef]
  rw [hL'j] at hU hT
  simp only [← hldef, ne_eq, hl, hqne, not_false_eq_true, if_true] at hU
  have := hL.totLen_le (L' := L') (by omega)
  rw [hqlen] at hT
  have : (L.seq j).length = l.length := rfl
  omega

theorem claim4_2b : Claim4_2b G P := by
  intro L hL v hv j
  set l := L.seq j with hldef
  set A := G.neighborFinset v ∩ l.toFinset with hAdef
  set I := A.image (fun x => l.idxOf x) with hIdef
  have hAl : ∀ x ∈ A, x ∈ l := fun x hx => by
    simpa using (Finset.mem_inter.mp hx).2
  have hAv : ∀ x ∈ A, G.Adj v x := fun x hx => by
    simpa using (Finset.mem_inter.mp hx).1
  have hinj : Set.InjOn (fun x => l.idxOf x) (A : Set V) := by
    intro x hx y _ hxy
    exact (List.idxOf_inj (hAl x hx)).mp hxy
  have hIA : I.card = A.card := Finset.card_image_of_injOn hinj
  have hidx : ∀ x ∈ A, l[l.idxOf x]? = some x := fun x hx =>
    List.getElem?_eq_some_iff.mpr ⟨List.idxOf_lt_length_of_mem (hAl x hx),
      List.getElem_idxOf _⟩
  rcases A.eq_empty_or_nonempty with hA | hA
  · rw [hA]; simp
  have hI : I.Nonempty := hA.image _
  set c0 := I.min' hI with hc0
  have hsub : I ⊆ Finset.Icc c0 (c0 + 2) := by
    intro c hc
    rw [Finset.mem_Icc]
    refine ⟨I.min'_le c hc, ?_⟩
    have hc0I := I.min'_mem hI
    rw [← hc0] at hc0I
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hc
    obtain ⟨y, hy, hyc⟩ := Finset.mem_image.mp hc0I
    rcases Nat.lt_or_ge c0 (l.idxOf x) with hlt | hge
    · rw [← hyc] at hlt ⊢
      exact claim4_2a L hL v hv j _ _ y x hlt (hidx y hy) (hidx x hx) (hAv y hy) (hAv x hx)
    · omega
  have hcard3 : I.card ≤ 3 := by
    have := Finset.card_le_card hsub
    rw [Nat.card_Icc] at this; omega
  refine ⟨by omega, fun h3 => ?_⟩
  have hIeq : I = Finset.Icc c0 (c0 + 2) := by
    apply Finset.eq_of_subset_of_card_le hsub
    rw [Nat.card_Icc, hIA, h3]; omega
  have hmemI : ∀ c, c0 ≤ c → c ≤ c0 + 2 → ∃ x ∈ A, l[c]? = some x := by
    intro c h1 h2
    have : c ∈ I := by rw [hIeq, Finset.mem_Icc]; exact ⟨h1, h2⟩
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp this
    exact ⟨x, hx, hidx x hx⟩
  refine ⟨c0 + 1, ⟨by omega, ?_, ?_⟩, ?_⟩
  · obtain ⟨x, _, hx⟩ := hmemI (c0 + 2) (by omega) le_rfl
    exact local_lt_of_getElem? hx
  · intro c hc1 hc2 x hx
    obtain ⟨y, hy, hy'⟩ := hmemI c (by omega) (by omega)
    rw [hx] at hy'; cases hy'
    exact hAv x hy
  · intro x hx hvx
    have hxA : x ∈ A := by simp [hAdef, hx, hvx]
    have : l.idxOf x ∈ Finset.Icc c0 (c0 + 2) := hsub (Finset.mem_image_of_mem _ hxA)
    rw [Finset.mem_Icc] at this
    exact ⟨l.idxOf x, by omega, by omega, hidx x hxA⟩

theorem claim4_2d (S : Setting G P) : Claim4_2d G P := by
  intro L hL ⟨i, hi⟩ v hv
  obtain ⟨-, -, -, -, hsum, -⟩ := claimA3 S L
  rw [hsum]
  have hb : ∀ j, (G.neighborFinset v ∩ L.block j).card ≤
      1 + 2 * (if L.seq j ≠ [] then 1 else 0) := by
    intro j
    by_cases hj : L.seq j = []
    · have := (claimA6cor S L hL j hj).2.2 v hv
      simp [hj]; omega
    · rw [local_block_res L hj]
      have := (claim4_2b L hL v hv j).1
      simp [hj]; omega
  have h1 := Finset.sum_le_sum (fun j (_ : j ∈ Finset.univ) => hb j)
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← local_card_used] at h1
  have hU : L.used.card + 1 ≤ k := by
    have hsub : L.used ⊆ Finset.univ.erase i := by
      intro j hj
      simp only [PL.used, Finset.mem_filter] at hj
      exact Finset.mem_erase.mpr ⟨by rintro rfl; exact hj.2 hi, Finset.mem_univ _⟩
    have := Finset.card_le_card hsub
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
      at this
    have : 1 ≤ k := Nat.pos_of_ne_zero (by rintro rfl; exact i.elim0)
    omega
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one] at h1
  omega

/-! ## Claim 4.3.0 -/

theorem local_empty_ok (j : Fin k) : PathOK G P j [] := (PL.empty G P).ok j

/-- The path `[s_i, u, t_i]`. -/
theorem local_path3_ok {i : Fin k} {u : V} (h1 : G.Adj (P.start i) u)
    (h2 : G.Adj u (P.finish i)) (hu1 : u ≠ P.start i) (hu2 : u ≠ P.finish i)
    (h12 : P.start i ≠ P.finish i) (huX : u ∉ terminalFinset P) :
    PathOK G P i [P.start i, u, P.finish i] := by
  refine ⟨?_, ?_, by simp, by simp, by simp, ?_⟩
  · simp [List.isChain_cons_cons, h1, h2]
  · simp [hu1.symm, hu2, h12]
  · intro x hx hX
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact Or.inl rfl
    · exact absurd hX huX
    · exact Or.inr rfl

theorem local_subset_of_card_inter {A B : Finset V} (h : B.card ≤ (A ∩ B).card) : B ⊆ A := by
  have := Finset.eq_of_subset_of_card_le (Finset.inter_subset_right (s₁ := A) (s₂ := B)) h
  rw [← this]; exact Finset.inter_subset_left

/-- The swap of 4.3.0: an interior vertex of a path of length `≥ 3` is not adjacent to both
terminals of an unresolved pair. -/
theorem local_no_swap (S : Setting G P) {L : PL G P} (hL : L.Minimal) {i j : Fin k}
    (hi : L.seq i = []) (hji : j ≠ i) (hlen : 4 ≤ (L.seq j).length) {u : V}
    (hu : u ∈ L.seq j) (hus : u ≠ P.start j) (hut : u ≠ P.finish j)
    (h1 : G.Adj (P.start i) u) (h2 : G.Adj (P.finish i) u) : False := by
  have hok := L.ok j
  have huX : u ∉ terminalFinset P := by
    intro hX
    rcases hok.avoid u hu hX with h | h
    · exact hus h
    · exact hut h
  have hus' : u ≠ P.start i := fun e => hok.other_start_not_mem S (Ne.symm hji) (e ▸ hu)
  have hut' : u ≠ P.finish i := fun e => hok.other_finish_not_mem S (Ne.symm hji) (e ▸ hu)
  have hq := local_path3_ok h1 h2.symm hus' hut' (S.hne i) huX
  let q : Fin k → List V := fun x => if x = i then [P.start i, u, P.finish i] else []
  let L' := local_replace L {i, j} q
    (by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      by_cases hxi : x = i
      · subst hxi; simpa [q] using hq
      · simpa [q, hxi] using local_empty_ok x)
    (by
      intro x hx x' hx' hxx z hz hz'
      by_cases hxi : x = i
      · subst hxi
        have : x' ≠ x := Ne.symm hxx
        simp [q, this] at hz'
      · simp [q, hxi] at hz)
    (by
      intro x hx x' hx' z hz hz'
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx hx'
      by_cases hxi : x = i
      · subst hxi
        simp only [q, if_true, List.mem_cons, List.not_mem_nil, or_false] at hz
        rcases hz with rfl | rfl | rfl
        · exact (L.ok x').other_start_not_mem S (Ne.symm hx'.1) hz'
        · exact L.disj j x' (Ne.symm hx'.2) _ hu hz'
        · exact (L.ok x').other_finish_not_mem S (Ne.symm hx'.1) hz'
      · simp [q, hxi] at hz)
  have hagree : ∀ x, x ≠ i → x ≠ j → L'.seq x = L.seq x := fun x hx hx' => by
    simp [L', hx, hx']
  have hL'i : L'.seq i = [P.start i, u, P.finish i] := by simp [L', q]
  have hL'j : L'.seq j = [] := by simp [L', q, hji]
  have hU := local_used_two i j (Ne.symm hji) hagree
  have hT := local_tot_two i j (Ne.symm hji) hagree
  have hjne : L.seq j ≠ [] := by intro h; rw [h] at hlen; simp at hlen
  rw [hL'i, hL'j, hi] at hU hT
  simp only [ne_eq, not_true_eq_false, if_false, hjne, not_false_eq_true, if_true,
    List.cons_ne_nil, List.length_cons, List.length_nil] at hU hT
  have := hL.totLen_le (L' := L') (by omega)
  omega

/-- The double replacement of 4.3.0 (`|B_j| = 3`). -/
theorem local_no_double (S : Setting G P) {L : PL G P} (hL : L.Minimal) {i j : Fin k}
    (hi : L.seq i = []) (hji : j ≠ i) {u v : V} (hl : L.seq j = [P.start j, u, P.finish j])
    (hv : v ∉ L.verts) (h1 : G.Adj (P.start i) u) (h2 : G.Adj (P.finish i) u)
    (h3 : G.Adj v (P.start j)) (h4 : G.Adj v u) (h5 : G.Adj v (P.finish j)) : False := by
  have hok := L.ok j
  have hu : u ∈ L.seq j := by rw [hl]; simp
  have hsj : P.start j ∈ L.seq j := by rw [hl]; simp
  have htj : P.finish j ∈ L.seq j := by rw [hl]; simp
  have hnd := hok.nodup
  rw [hl] at hnd
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnd
  have hus : u ≠ P.start j := Ne.symm hnd.1.1
  have hut : u ≠ P.finish j := hnd.2.1
  have huX : u ∉ terminalFinset P := by
    intro hX
    rcases hok.avoid u hu hX with h | h
    · exact hus h
    · exact hut h
  have hus' : u ≠ P.start i := fun e => hok.other_start_not_mem S (Ne.symm hji) (e ▸ hu)
  have hut' : u ≠ P.finish i := fun e => hok.other_finish_not_mem S (Ne.symm hji) (e ▸ hu)
  have hvV : ∀ x ∈ L.verts, v ≠ x := fun x hx e => hv (e ▸ hx)
  have hvX : v ∉ terminalFinset P := fun h => hv (local_X_subset_verts L h)
  have hqi := local_path3_ok h1 h2.symm hus' hut' (S.hne i) huX
  have hqj := local_path3_ok h3.symm h5 (hvV _ (local_X_subset_verts L (local_start_mem_X P j)))
    (hvV _ (local_X_subset_verts L (local_finish_mem_X P j))) (S.hne j) hvX
  have hdis : ∀ z ∈ [P.start i, u, P.finish i], z ∉ [P.start j, v, P.finish j] := by
    intro z hz hz'
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz hz'
    have hvu : v ≠ u := hvV u (local_mem_verts_of_mem_seq L hu)
    have hvs : v ≠ P.start i := hvV _ (local_X_subset_verts L (local_start_mem_X P i))
    have hvt : v ≠ P.finish i := hvV _ (local_X_subset_verts L (local_finish_mem_X P i))
    rcases hz with rfl | rfl | rfl <;> rcases hz' with h | h | h
    · exact hji (local_start_inj S h).symm
    · exact hvs h.symm
    · exact local_start_ne_finish S _ _ h
    · exact hus h
    · exact hvu h.symm
    · exact hut h
    · exact local_start_ne_finish S _ _ h.symm
    · exact hvt h.symm
    · exact hji (local_finish_inj S h).symm
  let q : Fin k → List V := fun x =>
    if x = i then [P.start i, u, P.finish i] else [P.start j, v, P.finish j]
  let L' := local_replace L {i, j} q
    (by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · simpa [q] using hqi
      · simpa [q, hji] using hqj)
    (by
      intro x hx x' hx' hxx z hz hz'
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx hx'
      rcases hx with rfl | rfl <;> rcases hx' with rfl | rfl
      · exact hxx rfl
      · simp only [q, if_true, hji, if_false] at hz hz'
        exact hdis z hz hz'
      · simp only [q, if_true, hji, if_false] at hz hz'
        exact hdis z hz' hz
      · exact hxx rfl)
    (by
      intro x hx x' hx' z hz hz'
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx hx'
      rcases hx with rfl | rfl
      · simp only [q, if_true, List.mem_cons, List.not_mem_nil, or_false] at hz
        rcases hz with rfl | rfl | rfl
        · exact (L.ok x').other_start_not_mem S (Ne.symm hx'.1) hz'
        · exact L.disj j x' (Ne.symm hx'.2) _ hu hz'
        · exact (L.ok x').other_finish_not_mem S (Ne.symm hx'.1) hz'
      · simp only [q, hji, if_false, List.mem_cons, List.not_mem_nil, or_false] at hz
        rcases hz with rfl | rfl | rfl
        · exact L.disj x x' (Ne.symm hx'.2) _ hsj hz'
        · exact hv (local_mem_verts_of_mem_seq L hz')
        · exact L.disj x x' (Ne.symm hx'.2) _ htj hz')
  have hagree : ∀ x, x ≠ i → x ≠ j → L'.seq x = L.seq x := fun x hx hx' => by
    simp [L', hx, hx']
  have hL'i : L'.seq i = [P.start i, u, P.finish i] := by simp [L', q]
  have hL'j : L'.seq j = [P.start j, v, P.finish j] := by simp [L', q, hji]
  have hU := local_used_two i j (Ne.symm hji) hagree
  rw [hL'i, hL'j, hi, hl] at hU
  simp only [ne_eq, not_true_eq_false, if_false, not_false_eq_true, if_true,
    List.cons_ne_nil] at hU
  have := hL.used_card_le L'
  omega


/-- 4.3.0 for `|B_j| ∈ {2, 4, 5, 6}`: `f_j ≤ |B_j| + 2`. -/
theorem local_f_le_B (S : Setting G P) {L : PL G P} (hL : L.Minimal) {i j : Fin k}
    (hi : L.seq i = []) (hji : j ≠ i) (hj : L.seq j ≠ []) (h3 : (L.seq j).length ≠ 3) :
    (G.neighborFinset (P.start i) ∩ L.block j).card +
      (G.neighborFinset (P.finish i) ∩ L.block j).card ≤ (L.block j).card + 2 := by
  set B := L.block j with hB
  have hBl : B = (L.seq j).toFinset := local_block_res L hj
  have hlenB : B.card = (L.seq j).length := (claimA3 S L).2.2.2.1 j hj
  have hint : (G.neighborFinset (P.start i) ∩ B ∩ (G.neighborFinset (P.finish i) ∩ B)).card
      ≤ 2 := by
    by_cases h2 : (L.seq j).length = 2
    · exact (Finset.card_le_card (Finset.inter_subset_left.trans Finset.inter_subset_right)).trans
        (by omega)
    · have h4 : 4 ≤ (L.seq j).length := by
        have := (L.ok j).two_le_length S hj; omega
      refine (Finset.card_le_card (t := {P.start j, P.finish j}) ?_).trans Finset.card_le_two
      intro z hz
      simp only [Finset.mem_inter, SimpleGraph.mem_neighborFinset] at hz
      simp only [Finset.mem_insert, Finset.mem_singleton]
      by_contra hne
      push Not at hne
      have hzl : z ∈ L.seq j := by
        have := hz.1.2; rw [hBl] at this; simpa using this
      exact local_no_swap S hL hi hji h4 hzl hne.1 hne.2 hz.1.1 hz.2.1
  have hun := Finset.card_union_add_card_inter (G.neighborFinset (P.start i) ∩ B)
    (G.neighborFinset (P.finish i) ∩ B)
  have hun' : (G.neighborFinset (P.start i) ∩ B ∪ G.neighborFinset (P.finish i) ∩ B).card
      ≤ B.card := Finset.card_le_card (Finset.union_subset Finset.inter_subset_right
        Finset.inter_subset_right)
  omega

/-- `f_i = 0` (4.3.0(α)). -/
theorem local_f_zero (S : Setting G P) {L : PL G P} (hL : L.Minimal) {i : Fin k}
    (hi : L.seq i = []) :
    (G.neighborFinset (P.start i) ∩ L.block i).card +
      (G.neighborFinset (P.finish i) ∩ L.block i).card = 0 := by
  have hA6 := claimA6cor S L hL i hi
  rw [local_block_unres L hi]
  have e1 : G.neighborFinset (P.start i) ∩ {P.start i, P.finish i} = ∅ := by
    ext x; simp only [Finset.mem_inter, SimpleGraph.mem_neighborFinset, Finset.mem_insert,
      Finset.mem_singleton, Finset.notMem_empty, iff_false, not_and]
    rintro h (rfl | rfl)
    · exact G.irrefl h
    · exact hA6.1 h
  have e2 : G.neighborFinset (P.finish i) ∩ {P.start i, P.finish i} = ∅ := by
    ext x; simp only [Finset.mem_inter, SimpleGraph.mem_neighborFinset, Finset.mem_insert,
      Finset.mem_singleton, Finset.notMem_empty, iff_false, not_and]
    rintro h (rfl | rfl)
    · exact hA6.1 h.symm
    · exact G.irrefl h
  rw [e1, e2]; simp

/-- `f_j ≤ 8` for `j ≠ i` (4.3.0(γ)); no outside vertex needed. -/
theorem local_f_le8 (S : Setting G P) {L : PL G P} (hL : L.Minimal) {i j : Fin k}
    (hi : L.seq i = []) (hji : j ≠ i) :
    (G.neighborFinset (P.start i) ∩ L.block j).card +
      (G.neighborFinset (P.finish i) ∩ L.block j).card ≤ 8 := by
  have ha1 : (G.neighborFinset (P.start i) ∩ L.block j).card ≤ (L.block j).card :=
    Finset.card_le_card Finset.inter_subset_right
  have ha2 : (G.neighborFinset (P.finish i) ∩ L.block j).card ≤ (L.block j).card :=
    Finset.card_le_card Finset.inter_subset_right
  have hBc := ((claimA3 S L).2.2.1 j)
  by_cases hj : L.seq j = []
  · have : (L.block j).card = 2 := by rw [local_block_unres L hj, Finset.card_pair (S.hne j)]
    omega
  by_cases h3 : (L.seq j).length = 3
  · have := (claimA3 S L).2.2.2.1 j hj
    omega
  · have := local_f_le_B S hL hi hji hj h3
    omega

theorem claim4_3_0 (S : Setting G P) : Claim4_3_0 G P := by
  intro L hL i hi v hv
  dsimp only
  have hA6 := claimA6cor S L hL i hi
  have hBi := local_block_unres L hi
  refine ⟨?_, hA6.2.2 v hv, ?_⟩
  · rw [hBi]
    have e1 : G.neighborFinset (P.start i) ∩ {P.start i, P.finish i} = ∅ := by
      ext x; simp only [Finset.mem_inter, SimpleGraph.mem_neighborFinset, Finset.mem_insert,
        Finset.mem_singleton, Finset.notMem_empty, iff_false, not_and]
      rintro h (rfl | rfl)
      · exact G.irrefl h
      · exact hA6.1 h
    have e2 : G.neighborFinset (P.finish i) ∩ {P.start i, P.finish i} = ∅ := by
      ext x; simp only [Finset.mem_inter, SimpleGraph.mem_neighborFinset, Finset.mem_insert,
        Finset.mem_singleton, Finset.notMem_empty, iff_false, not_and]
      rintro h (rfl | rfl)
      · exact hA6.1 h.symm
      · exact G.irrefl h
    rw [e1, e2]; simp
  intro j hji
  set B := L.block j with hB
  set a1 := (G.neighborFinset (P.start i) ∩ B).card
  set a2 := (G.neighborFinset (P.finish i) ∩ B).card
  set g := (G.neighborFinset v ∩ B).card
  have ha1 : a1 ≤ B.card := Finset.card_le_card Finset.inter_subset_right
  have ha2 : a2 ≤ B.card := Finset.card_le_card Finset.inter_subset_right
  have hg : g ≤ B.card := Finset.card_le_card Finset.inter_subset_right
  have hBc : 2 ≤ B.card ∧ B.card ≤ 6 := ((claimA3 S L).2.2.1 j)
  by_cases hj : L.seq j = []
  · have : B.card = 2 := by rw [hB, local_block_unres L hj, Finset.card_pair (S.hne j)]
    have := (claimA6cor S L hL j hj).2.2 v hv
    omega
  have hBl : B = (L.seq j).toFinset := local_block_res L hj
  have hlenB : B.card = (L.seq j).length := (claimA3 S L).2.2.2.1 j hj
  have hg3 : g ≤ 3 := by
    have := (claim4_2b L hL v hv j).1
    rw [← hBl] at this; exact this
  by_cases h3 : (L.seq j).length = 3
  · -- `|B_j| = 3`: the double replacement
    refine ⟨?_, by omega⟩
    by_contra hcon
    have hall : a1 = 3 ∧ a2 = 3 ∧ g = 3 := by omega
    obtain ⟨x, u, y, hxuy⟩ := List.length_eq_three.mp h3
    have hok := L.ok j
    have hx : x = P.start j := by
      have := hok.head hj; rw [hxuy] at this; simpa using this
    have hy : y = P.finish j := by
      have := hok.last hj; rw [hxuy] at this; simpa using this
    subst hx hy
    have hBe : B = {P.start j, u, P.finish j} := by rw [hBl, hxuy]; simp
    have s1 := local_subset_of_card_inter (A := G.neighborFinset (P.start i)) (B := B)
      (by omega)
    have s2 := local_subset_of_card_inter (A := G.neighborFinset (P.finish i)) (B := B)
      (by omega)
    have s3 := local_subset_of_card_inter (A := G.neighborFinset v) (B := B) (by omega)
    have hum : u ∈ B := by rw [hBe]; simp
    have hsm : P.start j ∈ B := by rw [hBe]; simp
    have htm : P.finish j ∈ B := by rw [hBe]; simp
    simp only [Finset.subset_iff, SimpleGraph.mem_neighborFinset] at s1 s2 s3
    exact local_no_double S hL hi hji hxuy hv (s1 hum) (s2 hum) (s3 hsm) (s3 hum) (s3 htm)
  · have : a1 + a2 ≤ B.card + 2 := local_f_le_B S hL hi hji hj h3
    omega

/-! ## 4.3, 4.3a -/

/-- `|N(x) \ V(L)| + Σ_j |N(x) ∩ B_j| = deg x`. -/
theorem local_nbr_card (S : Setting G P) (L : PL G P) (x : V) :
    (G.neighborFinset x \ L.verts).card + ∑ j, (G.neighborFinset x ∩ L.block j).card =
      G.degree x := by
  rw [← (claimA3 S L).2.2.2.2.1, Finset.card_sdiff_add_card_inter,
    SimpleGraph.card_neighborFinset_eq_degree]

/-- `Σ_j |B_j| = |V(L)|`. -/
theorem local_sum_blocks (S : Setting G P) (L : PL G P) :
    ∑ j, (L.block j).card = L.verts.card := by
  have := (claimA3 S L).2.2.2.2.1 Finset.univ
  simpa using this.symm

theorem claim4_3 (S : Setting G P) : Claim4_3 G P := by
  intro L hL i hi v hv
  have hdisjST : Disjoint (L.nbr i true) (L.nbr i false) := (claimA6cor S L hL i hi).2.1
  have h430 := claim4_3_0 S L hL i hi v hv
  dsimp only at h430
  obtain ⟨hfi, hgi, hjb⟩ := h430
  set fs := fun j => (G.neighborFinset (P.start i) ∩ L.block j).card with hfs
  set ft := fun j => (G.neighborFinset (P.finish i) ∩ L.block j).card with hft
  set g := fun j => (G.neighborFinset v ∩ L.block j).card with hg
  set c : Fin k → ℕ := fun j => if j = i then 1 else (L.block j).card + 5 with hc
  have hle : ∑ j, (fs j + ft j + g j) ≤ ∑ j, c j := by
    apply Finset.sum_le_sum
    intro j _
    by_cases hji : j = i
    · subst hji; simp only [hfs, hft, hg, hc, if_pos rfl]; omega
    · simp only [hfs, hft, hg, hc, if_neg hji]; exact (hjb j hji).1
  have hc1 := local_sum_one c (fun j => (L.block j).card + 5) i
    (fun x hx => by simp [hc, hx])
  have hBi : (L.block i).card = 2 := by
    rw [local_block_unres L hi, Finset.card_pair (S.hne i)]
  have hci : c i = 1 := by simp [hc]
  have h5 : ∑ j, ((L.block j).card + 5) = L.verts.card + 5 * k := by
    rw [Finset.sum_add_distrib, local_sum_blocks S L]; simp [mul_comm]
  have hsplit : ∑ j, (fs j + ft j + g j) = ∑ j, fs j + ∑ j, ft j + ∑ j, g j := by
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
  have ds := local_nbr_card S L (P.start i)
  have dt := local_nbr_card S L (P.finish i)
  have dv := local_nbr_card S L v
  have es : L.nbr i true = G.neighborFinset (P.start i) \ L.verts := rfl
  have et : L.nbr i false = G.neighborFinset (P.finish i) \ L.verts := rfl
  -- counting in `V`
  set B := L.nbr i true ∪ L.nbr i false with hB
  set C := G.neighborFinset v \ L.verts with hC
  have hBV : Disjoint L.verts B := by
    rw [Finset.disjoint_left]
    intro x hx hxB
    rcases Finset.mem_union.mp hxB with h | h
    · exact (PL.mem_nbr.mp h).2 hx
    · exact (PL.mem_nbr.mp h).2 hx
  have hCV : Disjoint L.verts C := by
    rw [Finset.disjoint_left]; intro x hx hxC; exact (Finset.mem_sdiff.mp hxC).2 hx
  have h1 : (L.verts ∪ (B ∪ C)).card = L.verts.card + (B ∪ C).card :=
    Finset.card_union_of_disjoint (Finset.disjoint_union_right.mpr ⟨hBV, hCV⟩)
  have h2 := Finset.card_union_add_card_inter B C
  have h3 : B ∩ C = G.neighborFinset v ∩ B := by
    ext x
    simp only [Finset.mem_inter, hC, Finset.mem_sdiff]
    constructor
    · rintro ⟨hb, hn, -⟩; exact ⟨hn, hb⟩
    · rintro ⟨hn, hb⟩; exact ⟨hb, hn, Finset.disjoint_right.mp hBV hb⟩
  have h4 : B.card = (L.nbr i true).card + (L.nbr i false).card :=
    Finset.card_union_of_disjoint hdisjST
  have h6 : (L.verts ∪ (B ∪ C)).card ≤ Fintype.card V := Finset.card_le_univ _
  rw [h3] at h2
  rw [← es] at ds; rw [← et] at dt
  have := S.hdeg (P.start i); have := S.hdeg (P.finish i); have := S.hdeg v
  have := S.hord
  simp only [hfs, hft, hg] at hsplit hle
  omega

theorem claim4_3a (S : Setting G P) : Claim4_3a G P := by
  intro L hL i hi
  set c : Fin k → ℕ := fun j => if j = i then 0 else 8 with hc
  have hle : ∑ j, ((G.neighborFinset (P.start i) ∩ L.block j).card +
      (G.neighborFinset (P.finish i) ∩ L.block j).card) ≤ ∑ j, c j := by
    apply Finset.sum_le_sum
    intro j _
    by_cases hji : j = i
    · subst hji; simp only [hc, if_pos rfl]; exact (local_f_zero S hL hi).le
    · simp only [hc, if_neg hji]; exact local_f_le8 S hL hi hji
  have hc1 := local_sum_one c (fun _ => 8) i (fun x hx => by simp [hc, hx])
  have hci : c i = 0 := by simp [hc]
  have h8 : ∑ _j : Fin k, (8 : ℕ) = 8 * k := by simp [mul_comm]
  rw [Finset.sum_add_distrib] at hle
  have ds := local_nbr_card S L (P.start i)
  have dt := local_nbr_card S L (P.finish i)
  have es : L.nbr i true = G.neighborFinset (P.start i) \ L.verts := rfl
  have et : L.nbr i false = G.neighborFinset (P.finish i) \ L.verts := rfl
  rw [← es] at ds; rw [← et] at dt
  have := S.hdeg (P.start i); have := S.hdeg (P.finish i)
  have := S.hk
  omega

/-! ## 4.4 -/

/-- 4.4(a, b) in the form: no `a ∈ S̄_i`, `c ∈ T̄_i` with `a = c` or `a ~ c`. -/
theorem local_cl_sep (S : Setting G P) {L : PL G P} (hL : L.Minimal) {i : Fin k}
    (hi : L.seq i = []) {a c : V} (ha : a ∈ L.cl i true) (hc : c ∈ L.cl i false)
    (hac : a = c ∨ G.Adj a c) : False := by
  obtain ⟨w1, hw1, hs1⟩ := claimA7 L i true a ha
  obtain ⟨w2, hw2, hs2⟩ := claimA7 L i false c hc
  have hA6 := claimA6 S L hL i hi
  simp only [term_true, term_false] at w1 w2 hs1 hs2 hw1 hw2
  have hsupp : ∀ x, x ∈ w1.support ∨ x ∈ w2.support →
      x ∉ L.verts ∨ x = P.start i ∨ x = P.finish i := by
    rintro x (hx | hx)
    · rcases hs1 x hx with h | h
      · exact Or.inr (Or.inl h)
      · exact Or.inl h
    · rcases hs2 x hx with h | h
      · exact Or.inr (Or.inr h)
      · exact Or.inl h
  rcases hac with rfl | hadj
  · refine hA6 (w1.append w2.reverse) (by simp; omega) ?_
    intro x hx
    rw [SimpleGraph.Walk.mem_support_append_iff, SimpleGraph.Walk.support_reverse,
      List.mem_reverse] at hx
    exact hsupp x hx
  · refine hA6 (w1.append (SimpleGraph.Walk.cons hadj w2.reverse)) (by simp; omega) ?_
    intro x hx
    rw [SimpleGraph.Walk.mem_support_append_iff, SimpleGraph.Walk.support_cons,
      List.mem_cons, SimpleGraph.Walk.support_reverse, List.mem_reverse] at hx
    rcases hx with hx | hx | hx
    · exact hsupp x (Or.inl hx)
    · exact hsupp x (Or.inl (by subst hx; exact w1.end_mem_support))
    · exact hsupp x (Or.inr hx)

theorem local_cl_union (S : Setting G P) {L : PL G P} (hL : L.Minimal) {i : Fin k}
    (hi : L.seq i = []) : L.cl i true ∪ L.cl i false = Finset.univ \ L.verts := by
  ext x
  simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_univ, true_and]
  constructor
  · rintro (h | h) <;> exact PL.not_mem_verts_of_mem_cl h
  · intro hx
    have h6 := claim4_3 S L hL i hi x hx
    obtain ⟨y, hy⟩ : (G.neighborFinset x ∩ (L.nbr i true ∪ L.nbr i false)).Nonempty := by
      rw [← Finset.card_pos]; omega
    rw [Finset.mem_inter, SimpleGraph.mem_neighborFinset, Finset.mem_union] at hy
    rcases hy with ⟨hxy, hy | hy⟩
    · exact Or.inl (PL.mem_cl.mpr ⟨hx, Or.inr ⟨y, hy, hxy⟩⟩)
    · exact Or.inr (PL.mem_cl.mpr ⟨hx, Or.inr ⟨y, hy, hxy⟩⟩)

theorem claim4_4 (S : Setting G P) : Claim4_4 G P := by
  intro L hL i hi b
  have hsep := fun {a c : V} => @local_cl_sep _ _ _ G _ k P S L hL i hi a c
  have hun := local_cl_union S hL hi
  cases b
  · refine ⟨?_, ?_, ?_⟩
    · rw [Finset.disjoint_left]; intro x hx hx'; exact hsep hx' hx (Or.inl rfl)
    · intro x hx y hy hxy; exact hsep hy hx (Or.inr hxy.symm)
    · simpa [Finset.union_comm] using hun
  · refine ⟨?_, ?_, ?_⟩
    · rw [Finset.disjoint_left]; intro x hx hx'; exact hsep hx hx' (Or.inl rfl)
    · intro x hx y hy hxy; exact hsep hx hy (Or.inr hxy)
    · simpa using hun

theorem claim4_4d (S : Setting G P) : Claim4_4d G P := by
  intro L hL i hi b x hx
  obtain ⟨-, hnadj, hun⟩ := claim4_4 S L hL i hi b
  have hxV := PL.not_mem_verts_of_mem_cl hx
  refine ⟨?_, ?_⟩
  · intro y hxy hy
    have : y ∈ L.cl i b ∪ L.cl i (!b) := by rw [hun]; simp [hy]
    rcases Finset.mem_union.mp this with h | h
    · exact h
    · exact absurd hxy (hnadj x hx y h)
  · have h6 := claim4_3 S L hL i hi x hxV
    have hsub : G.neighborFinset x ∩ (L.nbr i true ∪ L.nbr i false) ⊆
        G.neighborFinset x ∩ L.nbr i b := by
      intro y hy
      rw [Finset.mem_inter, SimpleGraph.mem_neighborFinset] at hy ⊢
      refine ⟨hy.1, ?_⟩
      have hy2 : y ∈ L.nbr i b ∨ y ∈ L.nbr i (!b) := by
        cases b <;> simpa [or_comm] using Finset.mem_union.mp hy.2
      rcases hy2 with h | h
      · exact h
      · exact absurd hy.1 (hnadj x hx y (PL.nbr_subset_cl L i (!b) h))
    exact h6.trans (Finset.card_le_card hsub)

/-! ## 4.5 -/

theorem claim4_5 (S : Setting G P) : Claim4_5 G P := by
  intro L hL i hi b ⟨x, hx⟩
  have hd := (claim4_4d S L hL i hi b x hx).1
  have hxV := PL.not_mem_verts_of_mem_cl hx
  have h2d := claim4_2d S L hL ⟨i, hi⟩ x hxV
  have hsub : G.neighborFinset x \ L.verts ⊆ (L.cl i b).erase x := by
    intro y hy
    rw [Finset.mem_sdiff, SimpleGraph.mem_neighborFinset] at hy
    exact Finset.mem_erase.mpr ⟨fun h => G.irrefl (h ▸ hy.1), hd y hy.1 hy.2⟩
  have h1 := Finset.card_le_card hsub
  rw [Finset.card_erase_of_mem hx] at h1
  have h3 := Finset.card_sdiff_add_card_inter (G.neighborFinset x) L.verts
  rw [SimpleGraph.card_neighborFinset_eq_degree] at h3
  have := S.hdeg x
  have : 1 ≤ (L.cl i b).card := Finset.card_pos.mpr ⟨x, hx⟩
  omega


end Local

end TW16
end HadwigerConstant
