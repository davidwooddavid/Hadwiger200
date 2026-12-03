import HadwigerConstant.NorinSteiner.Vendor.WoodTweaking.TW16Defs

/-!
# Thomas–Wollan Theorem 1.6: the optimal class, treacherous vertices, `R̃` and the final count

Blueprint `HadwigerConstant/TW16_blueprint.md`, §7–§9.

Every claim theorem takes `S : Setting G P` (sometimes unused) and the claim `Prop`s it
depends on as explicit hypotheses.  Deviations from the dependency lists of the plan
(all claims used are proved elsewhere):

* `claimT0` needs no claim hypotheses.
* `claim4_12` additionally uses `ClaimF0exists` (as in the review corrections).
* `claim4_16` additionally uses `ClaimF0exists`; it does not need `ClaimM2`.
* `claim4_13` additionally uses `ClaimF0exists`; it does not need `ClaimM1`, `ClaimM2`.
* `claim4_17` uses `Claim4_9` (instead of `Claim4_8R` + `ClaimRelSymm` + `Claim4_4`):
  `u ∈ S̃` and `v_a ∈ T̃` with `u ∼ v_a` contradicts the non-adjacency part of 4.9.
* `claimFinal` additionally uses `Claim4_14`.
-/

namespace HadwigerConstant
namespace TW16

open HadwigerLean HadwigerLean.Linkedness PL

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

universe u

variable {V : Type u} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {k : ℕ} {P : IndexedPairs (Fin k) V}

/-! ## Helpers -/

theorem rtilde_mem_of_get {L : PL G P} {j : Fin k} {m : ℕ} {u : V}
    (h : (L.seq j)[m]? = some u) : u ∈ L.verts :=
  mem_verts.mpr (Or.inr ⟨j, List.mem_of_getElem? h⟩)

theorem rtilde_pos_unique {L : PL G P} {j j' : Fin k} {m m' : ℕ} {u : V}
    (h : (L.seq j)[m]? = some u) (h' : (L.seq j')[m']? = some u) : j = j' ∧ m = m' := by
  have hj : j = j' := by
    by_contra hne
    exact L.disj j j' hne u (List.mem_of_getElem? h) (List.mem_of_getElem? h')
  subst hj
  refine ⟨rfl, ?_⟩
  have hm : m < (L.seq j).length := by
    obtain ⟨hm, -⟩ := List.getElem?_eq_some_iff.mp h
    exact hm
  exact (List.getElem?_inj hm (L.ok j).nodup).mp (h.trans h'.symm)

theorem rtilde_ne_of_pos {L : PL G P} {j : Fin k} {a b : ℕ} {x y : V}
    (hx : (L.seq j)[a]? = some x) (hy : (L.seq j)[b]? = some y) (hab : a ≠ b) : x ≠ y := by
  rintro rfl
  exact hab (rtilde_pos_unique hx hy).2

theorem rtilde_get_of_lt {l : List V} {m : ℕ} (h : m < l.length) : ∃ u, l[m]? = some u :=
  ⟨l[m], List.getElem?_eq_getElem h⟩

theorem rtilde_treach_tau {i : Fin k} {b0 : Bool} {L : PL G P} {u v : V}
    (h : TreachVia i b0 L u v) : v ∈ L.cl i (!b0) ∧ G.Adj u v := by
  obtain ⟨j, m, -, -, -, hN, -, -⟩ := h
  have : v ∈ G.neighborFinset u ∩ L.cl i (!b0) := by
    rw [hN]; exact Finset.mem_singleton_self v
  rw [Finset.mem_inter, SimpleGraph.mem_neighborFinset] at this
  exact ⟨this.2, this.1⟩

theorem rtilde_treach_unique {i : Fin k} {b0 : Bool} {L : PL G P} {u v w : V}
    (h : TreachVia i b0 L u v) (hw : w ∈ L.cl i (!b0)) (hadj : G.Adj u w) : w = v := by
  obtain ⟨j, m, -, -, -, hN, -, -⟩ := h
  have : w ∈ G.neighborFinset u ∩ L.cl i (!b0) :=
    Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset _ _ _).mpr hadj, hw⟩
  rw [hN] at this
  exact Finset.mem_singleton.mp this

theorem rtilde_treach_mem_verts {i : Fin k} {b0 : Bool} {L : PL G P} {u v : V}
    (h : TreachVia i b0 L u v) : u ∈ L.verts := by
  obtain ⟨j, m, -, -, hu, -⟩ := h
  exact rtilde_mem_of_get hu

/-- An internal entry of a list of a partial linkage is not a terminal. -/
theorem rtilde_internal_not_terminal {L : PL G P} {j : Fin k} {m : ℕ} {u : V}
    (h1 : 1 ≤ m) (h2 : m + 1 < (L.seq j).length) (hu : (L.seq j)[m]? = some u) :
    u ∉ terminalFinset P := by
  intro hX
  have hne : L.seq j ≠ [] := by
    intro h; rw [h] at h2; simp at h2
  have hok := L.ok j
  have hnd := hok.nodup
  rcases hok.avoid u (List.mem_of_getElem? hu) hX with h | h
  · have h0 : (L.seq j)[0]? = some (P.start j) := by
      rw [← List.head?_eq_getElem?]; exact hok.head hne
    rw [← h] at h0
    have := (rtilde_pos_unique hu h0).2
    omega
  · have hl : (L.seq j)[(L.seq j).length - 1]? = some (P.finish j) := by
      rw [← List.getLast?_eq_getElem?]; exact hok.last hne
    rw [← h] at hl
    have := (rtilde_pos_unique hu hl).2
    omega

theorem rtilde_min_eq (L : PL G P) (i : Fin k) (b : Bool) :
    min (L.cl i true).card (L.cl i false).card = min (L.cl i b).card (L.cl i (!b)).card := by
  cases b <;> simp [min_comm]

/-- Sum of a per-index bound: entries `≤ 2`, entry `i` `≤ 1`. -/
theorem rtilde_sum_le (c : Fin k → ℕ) (i : Fin k) (hc : ∀ j, c j ≤ 2) (hi : c i ≤ 1) :
    ∑ j, c j + 1 ≤ 2 * k := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
  have h1 : ∑ x ∈ Finset.univ.erase i, c x ≤ ∑ x ∈ Finset.univ.erase i, 2 :=
    Finset.sum_le_sum (fun j _ => hc j)
  rw [Finset.sum_const, smul_eq_mul, Finset.card_erase_of_mem (Finset.mem_univ i),
    Finset.card_univ, Fintype.card_fin] at h1
  have hk : 1 ≤ k := by have := i.isLt; omega
  have : (k - 1) * 2 + 2 = 2 * k := by
    cases k with
    | zero => omega
    | succ n => simp; ring
  omega

/-! ## Claim 4.11 -/

theorem claim4_11 (S : Setting G P) (O : Opt G P) (hD9 : ClaimD9 O) (h46c : Claim4_6c G P)
    (hF0 : ClaimF0 G P) : Claim4_11 O := by
  intro L hL v hv L' j m hflip
  obtain ⟨hmin, hunres, hsig, htau⟩ := hD9.2 L hL
  obtain ⟨u₂, hu₂⟩ := rtilde_get_of_lt (show m < (L.seq j).length by
    have := hflip.window.2.1; omega)
  refine ⟨hflip, hv, u₂, hu₂, ?_⟩
  by_contra hnp
  obtain ⟨-, hc2⟩ := h46c L L' v j m O.i O.b0 u₂ hmin hunres hflip hu₂ hv
  obtain ⟨hs', ht'⟩ := hc2 hnp
  obtain ⟨-, -, -, hmin', hunres', -⟩ := hF0 L L' v j m O.i u₂ hmin hunres hflip hu₂
  have hu₂τ : u₂ ∉ L.cl O.i (!O.b0) := fun h => not_mem_verts_of_mem_cl h (rtilde_mem_of_get hu₂)
  have hcs : (L'.cl O.i O.b0).card + 1 = (O.L0.cl O.i O.b0).card := by
    rw [hs', Finset.card_erase_add_one hv]; exact hsig
  have hct : (L'.cl O.i (!O.b0)).card = (O.L0.cl O.i (!O.b0)).card + 1 := by
    rw [ht', Finset.card_insert_of_notMem hu₂τ]; rw [htau]
  have hle := O.le
  have hD := hD9.1
  have hk := S.hk
  simp only [Opt.sig] at hD
  rcases O.O3 L' hmin' O.i hunres' with h | h <;> rw [rtilde_min_eq L' O.i O.b0] at h <;> omega

/-! ## Remark T0 -/

theorem claimT0 (S : Setting G P) (O : Opt G P) : ClaimT0 O := by
  intro L hL v hv L' j m u hflip hu
  constructor
  · intro hno
    obtain ⟨h1, h2, hw⟩ := hflip.window
    refine ⟨j, m, h1, h2, hu, ?_, ?_, ?_⟩
    · ext x
      simp only [Finset.mem_inter, SimpleGraph.mem_neighborFinset, Finset.mem_singleton]
      constructor
      · rintro ⟨hux, hx⟩
        by_contra hxv
        exact hno ⟨x, Finset.mem_erase.mpr ⟨hxv, hx⟩, hux⟩
      · rintro rfl
        exact ⟨(hw m (by omega) (by omega) u hu).symm, hv⟩
    · intro x hx; exact hw (m - 1) (by omega) (by omega) x hx
    · intro x hx; exact hw (m + 1) (by omega) (by omega) x hx
  · rintro htr ⟨w, hw, huw⟩
    obtain ⟨hwv, hwτ⟩ := Finset.mem_erase.mp hw
    exact hwv (rtilde_treach_unique htr hwτ huw)

/-! ## Claim 4.15 -/

theorem claim4_15 (S : Setting G P) (O : Opt G P) (hD9 : ClaimD9 O) (h44 : Claim4_4 G P)
    (h46c : Claim4_6c G P) (h411 : Claim4_11 O) (hF0 : ClaimF0 G P) : Claim4_15 O := by
  intro L hL v u j m hu htr w hw hwv L' j' m' hflip hpos
  obtain ⟨rfl, h1, h2⟩ := hpos
  obtain ⟨hmin, hunres, -, -⟩ := hD9.2 L hL
  have htr' := htr
  obtain ⟨j0, m0, hm1, hm2, hu0, hN, ha, hb⟩ := htr'
  obtain ⟨rfl, rfl⟩ := rtilde_pos_unique hu0 hu
  obtain ⟨hvτ, huv⟩ := rtilde_treach_tau htr
  obtain ⟨hw1, hw2, hwadj⟩ := hflip.window
  have hwu : G.Adj w u := hwadj m0 (by omega) (by omega) u hu
  obtain ⟨w2, hw2get⟩ := rtilde_get_of_lt (show m' < (L.seq j0).length by omega)
  have hvw2 : G.Adj v w2 := by
    rcases (by omega : m' = m0 - 1 ∨ m' = m0 ∨ m' = m0 + 1) with h | h | h
    · subst h; exact ha w2 hw2get
    · subst h
      rw [hu] at hw2get
      cases hw2get
      exact huv.symm
    · subst h; exact hb w2 hw2get
  have hpart := (h44 L hmin O.i hunres O.b0).2.2
  have hwσ : w ∈ L.cl O.i O.b0 := by
    have : w ∈ L.cl O.i O.b0 ∪ L.cl O.i (!O.b0) := by
      rw [hpart]; simp [hw]
    rcases Finset.mem_union.mp this with h | h
    · exact h
    · exact absurd (rtilde_treach_unique htr h hwu.symm) hwv
  obtain ⟨-, -, u₂', hu₂', hex⟩ := h411 L hL w hwσ L' j0 m' hflip
  rw [hw2get] at hu₂'
  cases hu₂'
  obtain ⟨hc1, -⟩ := h46c L L' w j0 m' O.i O.b0 w2 hmin hunres hflip hw2get hwσ
  obtain ⟨hs', ht'⟩ := hc1 hex
  obtain ⟨-, -, -, hmin', hunres', -⟩ := hF0 L L' w j0 m' O.i w2 hmin hunres hflip hw2get
  have := (h44 L' hmin' O.i hunres' O.b0).2.1 w2 (by rw [hs']; exact Finset.mem_insert_self _ _)
    v (by rw [ht']; exact hvτ)
  exact this hvw2.symm

/-! ## Claim 4.16 -/

/-- One step of Claim 4.16. -/
theorem rtilde_treach_step (S : Setting G P) (O : Opt G P) (hD9 : ClaimD9 O)
    (hM1 : ClaimM1 G P) (h415 : Claim4_15 O) (h44d : Claim4_4d G P) (h46c : Claim4_6c G P)
    (hF0 : ClaimF0 G P) (hF0e : ClaimF0exists G P)
    {L L' : PL G P} {u v : V} (hL : O.InClass L) (htr : O.Treach L u v)
    (hst : PL.StepMod O.i O.b0 {v} L L') :
    O.InClass L' ∧ v ∈ O.tau L' ∧ O.Treach L' u v := by
  have hst' := hst
  obtain ⟨b, w, hstep, hwW, hWsub⟩ := hst'
  have hL' : O.InClass L' := Relation.ReflTransGen.tail hL ⟨b, w, hstep⟩
  have hvτ' : v ∈ O.tau L' := (hM1 _ _ _ _ _ hst).1 (Finset.mem_singleton_self v)
  refine ⟨hL', hvτ', ?_⟩
  obtain ⟨hmin, hunres, -, -⟩ := hD9.2 L hL
  obtain ⟨hmin', hunres', -, -⟩ := hD9.2 L' hL'
  obtain ⟨-, -, j', m', hflip, -, w2, hw2, -⟩ := hstep
  have hwv : w ≠ v := fun h => hwW (by simp [h])
  have htr' := htr
  obtain ⟨j, m, hm1, hm2, hu, hN, ha, hb⟩ := htr'
  have hnot := h415 L hL v u j m hu htr w hflip.out hwv L' j' m' hflip
  have hlen : (L'.seq j).length = (L.seq j).length := by
    rw [hflip.seq_eq]
    by_cases hj : j = j'
    · subst hj; simp
    · rw [Function.update_of_ne hj]
  have hpos : ∀ c, m ≤ c + 1 → c ≤ m + 1 → (L'.seq j)[c]? = (L.seq j)[c]? := by
    intro c hc1 hc2
    rw [hflip.seq_eq]
    by_cases hj : j = j'
    · subst hj
      rw [Function.update_self]
      exact List.getElem?_set_ne (by omega)
    · rw [Function.update_of_ne hj]
  obtain ⟨hvτ, huv⟩ := rtilde_treach_tau htr
  have hvout' : v ∉ L'.verts := not_mem_verts_of_mem_cl hvτ'
  have hu' : (L'.seq j)[m]? = some u := by rw [hpos m (by omega) (by omega)]; exact hu
  have hwin : L'.Window v j m := by
    refine ⟨hm1, by omega, ?_⟩
    intro c hc1 hc2 x hx
    rw [hpos c hc1 hc2] at hx
    rcases (by omega : c = m - 1 ∨ c = m ∨ c = m + 1) with h | h | h
    · subst h; exact ha x hx
    · subst h; rw [hu] at hx; cases hx; exact huv.symm
    · subst h; exact hb x hx
  obtain ⟨L'', hflip''⟩ := hF0e L' v j m hvout' hwin
  by_contra hnt
  have hex : ∃ w' ∈ (O.tau L').erase v, G.Adj u w' := by
    by_contra hno
    exact hnt ((claimT0 S O L' hL' v hvτ' L'' j m u hflip'' hu').mp hno)
  have hstep'' : PL.Step O.i (!O.b0) v L' L'' := ⟨hmin', hunres', j, m, hflip'', hvτ', u, hu', hex⟩
  have hL'' : O.InClass L'' := Relation.ReflTransGen.tail hL' ⟨_, _, hstep''⟩
  obtain ⟨hmin'', hunres'', -, -⟩ := hD9.2 L'' hL''
  obtain ⟨hc1, -⟩ := h46c L' L'' v j m O.i (!O.b0) u hmin' hunres' hflip'' hu' hvτ'
  have hτ'' := (hc1 hex).1
  have huτ'' : u ∈ L''.cl O.i (!O.b0) := by rw [hτ'']; exact Finset.mem_insert_self _ _
  have h6 := (h44d L'' hmin'' O.i hunres'' (!O.b0) u huτ'').2
  obtain ⟨-, -, hV', -⟩ := hF0 L L' w j' m' O.i w2 hmin hunres hflip hw2
  obtain ⟨-, -, hV'', -⟩ := hF0 L' L'' v j m O.i u hmin' hunres' hflip'' hu'
  have hsub : G.neighborFinset u ∩ L''.nbr O.i (!O.b0) ⊆ {w2, u} := by
    intro x hx
    rw [Finset.mem_inter, SimpleGraph.mem_neighborFinset, mem_nbr] at hx
    obtain ⟨hux, htx, hx''⟩ := hx
    by_contra hx2
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx2
    obtain ⟨hxw2, hxu⟩ := hx2
    have hxL : x ∉ L.verts := by
      intro hxL
      apply hx''
      rw [hV'', hV']
      exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hxu,
        Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hxw2, hxL⟩)⟩)
    have hxτ : x ∈ L.cl O.i (!O.b0) := nbr_subset_cl L _ _ (mem_nbr.mpr ⟨htx, hxL⟩)
    have hxv : x = v := rtilde_treach_unique htr hxτ hux
    apply hx''
    rw [hV'', hxv]
    exact Finset.mem_insert_self _ _
  have := Finset.card_le_card hsub
  have h2 : ({w2, u} : Finset V).card ≤ 2 := Finset.card_le_two
  omega

theorem claim4_16 (S : Setting G P) (O : Opt G P) (hD9 : ClaimD9 O) (hM1 : ClaimM1 G P)
    (h415 : Claim4_15 O) (h44d : Claim4_4d G P) (h46c : Claim4_6c G P) (hF0 : ClaimF0 G P)
    (hF0e : ClaimF0exists G P) : Claim4_16 O := by
  intro L hL v hv u htr L' hrel
  suffices H : O.InClass L' ∧ v ∈ O.tau L' ∧ O.Treach L' u v from ⟨H.2.1, H.2.2⟩
  induction hrel with
  | refl => exact ⟨hL, hv, htr⟩
  | tail _ hstep ih =>
    obtain ⟨hLb, -, htrb⟩ := ih
    exact rtilde_treach_step S O hD9 hM1 h415 h44d h46c hF0 hF0e hLb htrb hstep

/-! ## Remark T1 -/

theorem claimT1 (S : Setting G P) (O : Opt G P) (hD9 : ClaimD9 O) (h42b : Claim4_2b G P) :
    ClaimT1 O := by
  classical
  intro L hL
  obtain ⟨hmin, hunres, -, -⟩ := hD9.2 L hL
  have hcons : ∀ j m u u' v v', (L.seq j)[m]? = some u → (L.seq j)[m + 1]? = some u' →
      O.Treach L u v → O.Treach L u' v' → False := by
    intro j m u u' v v' hu hu' htu htu'
    obtain ⟨hvτ, huv⟩ := rtilde_treach_tau htu
    have h1 := htu
    obtain ⟨j1, m1, hm1, hm2, hu1, -, ha, hb⟩ := h1
    obtain ⟨hj1, hm1e⟩ := rtilde_pos_unique hu1 hu
    subst j1; subst m1
    have h2 := htu'
    obtain ⟨j2, m2, hm1', hm2', hu2, -, ha', hb'⟩ := h2
    obtain ⟨hj2, hm2e⟩ := rtilde_pos_unique hu2 hu'
    subst j2; subst m2
    have hvu' : G.Adj v u' := hb u' hu'
    have hvv' : v = v' := rtilde_treach_unique htu' hvτ hvu'.symm
    subst hvv'
    obtain ⟨x0, hx0⟩ := rtilde_get_of_lt (show m - 1 < (L.seq j).length by omega)
    obtain ⟨x3, hx3⟩ := rtilde_get_of_lt (show m + 1 + 1 < (L.seq j).length by omega)
    have hv0 := ha x0 hx0
    have hv3 := hb' x3 hx3
    have hvout : v ∉ L.verts := not_mem_verts_of_mem_cl hvτ
    have hle := (h42b L hmin v hvout j).1
    have hsub : ({x0, u, u', x3} : Finset V) ⊆ G.neighborFinset v ∩ (L.seq j).toFinset := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rw [Finset.mem_inter, SimpleGraph.mem_neighborFinset, List.mem_toFinset]
      rcases hx with rfl | rfl | rfl | rfl
      · exact ⟨hv0, List.mem_of_getElem? hx0⟩
      · exact ⟨huv.symm, List.mem_of_getElem? hu⟩
      · exact ⟨hvu', List.mem_of_getElem? hu'⟩
      · exact ⟨hv3, List.mem_of_getElem? hx3⟩
    have hcard : ({x0, u, u', x3} : Finset V).card = 4 := by
      have n01 := rtilde_ne_of_pos hx0 hu (by omega)
      have n02 := rtilde_ne_of_pos hx0 hu' (by omega)
      have n03 := rtilde_ne_of_pos hx0 hx3 (by omega)
      have n12 := rtilde_ne_of_pos hu hu' (by omega)
      have n13 := rtilde_ne_of_pos hu hx3 (by omega)
      have n23 := rtilde_ne_of_pos hu' hx3 (by omega)
      rw [Finset.card_insert_of_notMem (by simp [n01, n02, n03]),
        Finset.card_insert_of_notMem (by simp [n12, n13]), Finset.card_pair n23]
    have := Finset.card_le_card hsub
    omega
  refine ⟨hcons, ?_⟩
  let Tr : Fin k → Finset V := fun j =>
    (L.seq j).toFinset.filter (fun u => ∃ v, O.Treach L u v)
  have hTr : ∀ j, (Tr j).card ≤ 2 := by
    intro j
    have hidx : ∀ u ∈ Tr j, 1 ≤ (L.seq j).idxOf u ∧ (L.seq j).idxOf u + 1 < (L.seq j).length ∧
        (L.seq j)[(L.seq j).idxOf u]? = some u ∧ ∃ v, O.Treach L u v := by
      intro u hu
      simp only [Tr, Finset.mem_filter, List.mem_toFinset] at hu
      obtain ⟨hmem, v, htr⟩ := hu
      have hget := List.getElem?_idxOf hmem
      have htr' := htr
      obtain ⟨j1, m1, hm1, hm2, hu1, -⟩ := htr'
      obtain ⟨rfl, rfl⟩ := rtilde_pos_unique hu1 hget
      exact ⟨hm1, hm2, hget, v, htr⟩
    refine le_trans (Finset.card_le_card_of_injOn (fun u => ((L.seq j).idxOf u - 1) / 2)
      (t := Finset.range 2) ?_ ?_) (by simp)
    · intro u hu
      obtain ⟨h1, h2, -⟩ := hidx u hu
      have := (L.ok j).short
      simp only [Finset.coe_range, Set.mem_Iio]
      omega
    · intro u hu u' hu' heq
      obtain ⟨h1, h2, hg, v, ht⟩ := hidx u hu
      obtain ⟨h1', h2', hg', v', ht'⟩ := hidx u' hu'
      simp only at heq
      by_contra hne
      have hidne : (L.seq j).idxOf u ≠ (L.seq j).idxOf u' := by
        intro h
        rw [h] at hg
        rw [hg] at hg'
        exact hne (Option.some_inj.mp hg')
      have := (L.ok j).short
      rcases (by omega : (L.seq j).idxOf u' = (L.seq j).idxOf u + 1 ∨
          (L.seq j).idxOf u = (L.seq j).idxOf u' + 1) with h | h
      · rw [h] at hg'; exact hcons j _ u u' v v' hg hg' ht ht'
      · rw [h] at hg; exact hcons j _ u' u v' v hg' hg ht' ht
  calc _ ≤ ((Finset.univ.erase O.i).biUnion Tr).card := by
        apply Finset.card_le_card
        intro u hu
        rw [Finset.mem_filter] at hu
        obtain ⟨-, v, htr⟩ := hu
        have htr' := htr
        obtain ⟨j, m, hm1, hm2, hu, -⟩ := htr'
        rw [Finset.mem_biUnion]
        refine ⟨j, Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩, ?_⟩
        · rintro rfl; rw [hunres] at hu; simp at hu
        · simp only [Tr, Finset.mem_filter, List.mem_toFinset]
          exact ⟨List.mem_of_getElem? hu, v, htr⟩
    _ ≤ ∑ j ∈ Finset.univ.erase O.i, (Tr j).card := Finset.card_biUnion_le
    _ ≤ ∑ j ∈ Finset.univ.erase O.i, 2 := Finset.sum_le_sum (fun j _ => hTr j)
    _ = 2 * (k - 1) := by
        rw [Finset.sum_const, smul_eq_mul, Finset.card_erase_of_mem (Finset.mem_univ _),
          Finset.card_univ, Fintype.card_fin, mul_comm]

/-! ## Claim 4.12 -/

theorem claim4_12 (h41 : EgawaKKY.{u}) (S : Setting G P) (O : Opt G P) (hD9 : ClaimD9 O)
    (hA3 : ClaimA3 G P) (hA6c : ClaimA6cor G P) (h42b : Claim4_2b G P) (h44d : Claim4_4d G P)
    (h46c : Claim4_6c G P) (h411 : Claim4_11 O) (hF0e : ClaimF0exists G P) : Claim4_12 O := by
  classical
  have hne : O.St.Nonempty := by
    obtain ⟨x, hx⟩ := Finset.card_pos.mp O.pos
    exact ⟨x, cl_subset_tl _ _ _ hx⟩
  obtain ⟨v, hvS, hvmin⟩ := Finset.exists_min_image O.St (degIn G O.St) hne
  obtain ⟨L, hL, hvσ⟩ := mem_tl.mp hvS
  obtain ⟨hmin, hunres, -, -⟩ := hD9.2 L hL
  have hvout : v ∉ L.verts := not_mem_verts_of_mem_cl hvσ
  have hsubV : G.neighborFinset v \ O.St ⊆ L.verts := by
    intro y hy
    rw [Finset.mem_sdiff, SimpleGraph.mem_neighborFinset] at hy
    by_contra hyL
    exact hy.2 (mem_tl.mpr ⟨L, hL, (h44d L hmin O.i hunres O.b0 v hvσ).1 y hy.1 hyL⟩)
  have hA := (hA3 L).2.2.2.2.1 (G.neighborFinset v \ O.St)
  rw [Finset.inter_eq_left.mpr hsubV] at hA
  have hcj : ∀ j, ((G.neighborFinset v \ O.St) ∩ L.block j).card ≤ 2 ∧
      (L.seq j = [] → ((G.neighborFinset v \ O.St) ∩ L.block j).card ≤ 1) := by
    intro j
    have hun : L.seq j = [] → ((G.neighborFinset v \ O.St) ∩ L.block j).card ≤ 1 := by
      intro hj
      refine le_trans (Finset.card_le_card ?_) ((hA6c L hmin j hj).2.2 v hvout)
      intro x; simp only [Finset.mem_inter, Finset.mem_sdiff]; tauto
    refine ⟨?_, hun⟩
    by_cases hj : L.seq j = []
    · exact (hun hj).trans (by norm_num)
    have hblock : L.block j = (L.seq j).toFinset := by simp [PL.block, hj]
    obtain ⟨hle3, h3⟩ := h42b L hmin v hvout j
    have hsub1 : (G.neighborFinset v \ O.St) ∩ L.block j ⊆
        G.neighborFinset v ∩ (L.seq j).toFinset := by
      rw [hblock]; intro x; simp only [Finset.mem_inter, Finset.mem_sdiff]; tauto
    rcases (by omega : (G.neighborFinset v ∩ (L.seq j).toFinset).card ≤ 2 ∨
        (G.neighborFinset v ∩ (L.seq j).toFinset).card = 3) with h | h
    · exact (Finset.card_le_card hsub1).trans h
    obtain ⟨m, hwin, -⟩ := h3 h
    obtain ⟨u₂, hu₂⟩ := rtilde_get_of_lt (show m < (L.seq j).length by
      have := hwin.2.1; omega)
    obtain ⟨L', hflip⟩ := hF0e L v j m hvout hwin
    have hprop := h411 L hL v hvσ L' j m hflip
    have hstep : PL.Step O.i O.b0 v L L' := ⟨hmin, hunres, j, m, hprop⟩
    obtain ⟨-, -, u₂', hu₂', hex⟩ := hprop
    rw [hu₂] at hu₂'
    cases hu₂'
    obtain ⟨hc1, -⟩ := h46c L L' v j m O.i O.b0 u₂ hmin hunres hflip hu₂ hvσ
    have hu₂S : u₂ ∈ O.St := mem_tl.mpr ⟨L', Relation.ReflTransGen.tail hL ⟨_, _, hstep⟩,
      by rw [(hc1 hex).1]; exact Finset.mem_insert_self _ _⟩
    have hu₂N : u₂ ∈ G.neighborFinset v ∩ (L.seq j).toFinset := by
      rw [Finset.mem_inter, SimpleGraph.mem_neighborFinset, List.mem_toFinset]
      exact ⟨hwin.2.2 m (by omega) (by omega) u₂ hu₂, List.mem_of_getElem? hu₂⟩
    have hsub2 : (G.neighborFinset v \ O.St) ∩ L.block j ⊆
        (G.neighborFinset v ∩ (L.seq j).toFinset).erase u₂ := by
      intro x hx
      refine Finset.mem_erase.mpr ⟨?_, hsub1 hx⟩
      rintro rfl
      exact (Finset.mem_sdiff.mp (Finset.mem_inter.mp hx).1).2 hu₂S
    have := Finset.card_le_card hsub2
    rw [Finset.card_erase_of_mem hu₂N, h] at this
    exact this
  have hsum := rtilde_sum_le (fun j => ((G.neighborFinset v \ O.St) ∩ L.block j).card) O.i
    (fun j => (hcj j).1) ((hcj O.i).2 hunres)
  have hout : (G.neighborFinset v \ O.St).card + 1 ≤ 2 * k := by rw [hA]; exact hsum
  have hdeg := S.hdeg v
  have hsplit := Finset.card_inter_add_card_sdiff (G.neighborFinset v) O.St
  rw [G.card_neighborFinset_eq_degree] at hsplit
  have hdv : 3 * k + 1 ≤ degIn G O.St v := by unfold degIn; omega
  have hδ : ∀ x ∈ O.St, 3 * k + 1 ≤ degIn G O.St x := fun x hx => hdv.trans (hvmin x hx)
  have hcardS : 3 * k + 2 ≤ O.St.card := by
    have hsub : G.neighborFinset v ∩ O.St ⊆ O.St.erase v := by
      intro x hx
      rw [Finset.mem_inter, SimpleGraph.mem_neighborFinset] at hx
      exact Finset.mem_erase.mpr ⟨fun h => hx.1.ne h.symm, hx.2⟩
    have := Finset.card_le_card hsub
    rw [Finset.card_erase_of_mem hvS] at this
    unfold degIn at hdv
    omega
  by_cases h4 : 4 * k ≤ O.St.card
  · exact Or.inl h4
  · exact Or.inr ⟨hcardS, kLinked_induce_of_egawaKKY h41 G O.St k (3 * k + 1) S.hk (by omega)
      hδ (fun h => absurd h h4) (fun _ => by omega)⟩

/-! ## The choices `(L₁, v₁)`, `(L₂, v₂)` -/

theorem rtilde_exists_max (Q : ℕ → Prop) (N : ℕ) (hex : ∃ n, Q n) (hle : ∀ n, Q n → n ≤ N) :
    ∃ n, Q n ∧ ∀ m, Q m → m ≤ n := by
  classical
  obtain ⟨n0, hn0⟩ := hex
  exact ⟨Nat.findGreatest Q N, Nat.findGreatest_spec (hle n0 hn0) hn0,
    fun m hm => Nat.le_findGreatest (hle m hm) hm⟩

theorem rtilde_theta_le (O : Opt G P) (L : PL G P) (v : V) : O.θ L v ≤ Fintype.card V := by
  unfold Opt.θ PL.theta
  exact Finset.card_le_univ _

theorem rtilde_tau_card (O : Opt G P) (hD9 : ClaimD9 O) {L : PL G P} (hL : O.InClass L) :
    2 * k + 3 ≤ (O.tau L).card := by
  rw [(hD9.2 L hL).2.2.2]
  have h1 := hD9.1
  have h2 := O.le
  simp only [Opt.sig, Opt.tau] at *
  omega

theorem claimChoice12 (S : Setting G P) (O : Opt G P) (hD9 : ClaimD9 O) : ClaimChoice12 O := by
  classical
  have hτ0 := rtilde_tau_card O hD9 (L := O.L0) Relation.ReflTransGen.refl
  obtain ⟨n1, ⟨L1, v1, hL1, hv1, hθ1⟩, hmax1⟩ := rtilde_exists_max
    (fun n => ∃ L v, O.InClass L ∧ v ∈ O.tau L ∧ O.θ L v = n) (Fintype.card V)
    (by
      obtain ⟨v, hv⟩ := Finset.card_pos.mp (by omega : 0 < (O.tau O.L0).card)
      exact ⟨_, O.L0, v, Relation.ReflTransGen.refl, hv, rfl⟩)
    (by rintro n ⟨L, v, -, -, rfl⟩; exact rtilde_theta_le O L v)
  have hτ1 := rtilde_tau_card O hD9 hL1
  obtain ⟨n2, ⟨L2, v2, hL2, hv2, hne, hθ2⟩, hmax2⟩ := rtilde_exists_max
    (fun n => ∃ L v, O.RelMod {v1} L1 L ∧ v ∈ O.tau L ∧ v ≠ v1 ∧ O.θ L v = n) (Fintype.card V)
    (by
      obtain ⟨v, hv, hvne⟩ := Finset.exists_mem_ne (by omega : 1 < (O.tau L1).card) v1
      exact ⟨_, L1, v, Relation.ReflTransGen.refl, hv, hvne, rfl⟩)
    (by rintro n ⟨L, v, -, -, -, rfl⟩; exact rtilde_theta_le O L v)
  exact ⟨⟨L1, v1, L2, v2, hL1, hv1, fun L v hL hv => hθ1 ▸ hmax1 _ ⟨L, v, hL, hv, rfl⟩,
    hL2, hv2, hne, fun L v hL hv hvne => hθ2 ▸ hmax2 _ ⟨L, v, hL, hv, hvne, rfl⟩⟩⟩

/-! ## D12 derived facts, first part -/

theorem claimD12a (S : Setting G P) {O : Opt G P} (hM2 : ClaimM2 G P) (C : Choice12 O) :
    ClaimD12a C := by
  obtain ⟨hrel12, hprop12, -, -⟩ := hM2 _ _ _ _ _ C.rel2
  have hL2 : O.InClass C.L2 := Relation.ReflTransGen.trans C.rel1 hrel12
  have hv1 : C.v1 ∈ O.tau C.L2 :=
    hprop12 (Finset.singleton_subset_iff.mpr C.mem1) (Finset.mem_singleton_self _)
  have hW : ({C.v1, C.v2} : Finset V) ⊆ O.tau C.L2 := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact hv1
    · exact C.mem2
  have hcls : ∀ L, O.RelMod {C.v1, C.v2} C.L2 L →
      O.InClass L ∧ C.v1 ∈ O.tau L ∧ C.v2 ∈ O.tau L := by
    intro L hL
    obtain ⟨hr, hp, -, -⟩ := hM2 _ _ _ _ _ hL
    have := hp hW
    exact ⟨Relation.ReflTransGen.trans hL2 hr, this (by simp), this (by simp)⟩
  refine ⟨C.rel1, hL2, hv1, hcls, ?_, mem_tl.mpr ⟨_, hL2, hv1⟩, mem_tl.mpr ⟨_, hL2, C.mem2⟩,
    ?_, ?_⟩
  · intro x hx
    obtain ⟨L, hL, hx, -, -⟩ := Opt.mem_Rt.mp hx
    exact mem_tl.mpr ⟨L, (hcls L hL).1, hx⟩
  · intro h
    obtain ⟨_, _, _, h1, _⟩ := Opt.mem_Rt.mp h
    exact h1 rfl
  · intro h
    obtain ⟨_, _, _, _, h2⟩ := Opt.mem_Rt.mp h
    exact h2 rfl

/-! ## Claim 4.13 -/

/-- Claim 4.13 with the treacherous set given abstractly by its membership predicate. -/
theorem rtilde_413_core (S : Setting G P) {O : Opt G P} (hD9 : ClaimD9 O) (C : Choice12 O)
    (hD12a : ClaimD12a C) (hA3 : ClaimA3 G P) (hA6c : ClaimA6cor G P) (h42b : Claim4_2b G P)
    (h44 : Claim4_4 G P) (h44d : Claim4_4d G P) (h46c : Claim4_6c G P) (h49 : Claim4_9 G P)
    (hT0 : ClaimT0 O) (hF0e : ClaimF0exists G P)
    (L : PL G P) (hL : O.RelMod {C.v1, C.v2} C.L2 L) (v : V) (hvR : v ∈ C.Rt)
    (hvout : v ∉ L.verts) (Z : Finset V) (hZ : ∀ u, u ∈ Z ↔ O.Treach L u v ∧ u ∉ C.Rt) :
    3 * k ≤ degIn G C.Rt v + Z.card + 1 := by
  classical
  obtain ⟨hLc, hv1L, hv2L⟩ := hD12a.2.2.2.1 L hL
  obtain ⟨hmin, hunres, -, -⟩ := hD9.2 L hLc
  have hvT : v ∈ O.Tt := hD12a.2.2.2.2.1 hvR
  obtain ⟨-, -, -, hvne1, hvne2⟩ := Opt.mem_Rt.mp hvR
  have hvτ : v ∈ O.tau L := by
    have : v ∈ L.cl O.i O.b0 ∪ L.cl O.i (!O.b0) := by
      rw [(h44 L hmin O.i hunres O.b0).2.2]; simp [hvout]
    rcases Finset.mem_union.mp this with h | h
    · exact absurd hvT (Finset.disjoint_left.mp (h49 O.L0 O.i O.minimal O.unres O.b0).1
        (mem_tl.mpr ⟨L, hLc, h⟩))
    · exact h
  have hW : ({C.v1, C.v2} : Finset V) ⊆ O.tau L := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact hv1L
    · exact hv2L
  -- neighbours outside `V(L)`
  have hout : (G.neighborFinset v \ C.Rt) \ L.verts ⊆ {C.v1, C.v2} := by
    intro y hy
    simp only [Finset.mem_sdiff, SimpleGraph.mem_neighborFinset] at hy
    obtain ⟨⟨hvy, hyR⟩, hyL⟩ := hy
    have hyτ := (h44d L hmin O.i hunres (!O.b0) v hvτ).1 y hvy hyL
    by_contra hy12
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hy12
    exact hyR (Opt.mem_Rt.mpr ⟨L, hL, hyτ, hy12.1, hy12.2⟩)
  have hout2 : ((G.neighborFinset v \ C.Rt) \ L.verts).card ≤ 2 :=
    (Finset.card_le_card hout).trans Finset.card_le_two
  -- neighbours inside `V(L)`, block by block
  have hA := (hA3 L).2.2.2.2.1 (G.neighborFinset v \ C.Rt)
  have hAZ := (hA3 L).2.2.2.2.1 Z
  have hcj : ∀ j, ((G.neighborFinset v \ C.Rt) ∩ L.block j).card ≤ 2 + (Z ∩ L.block j).card ∧
      (L.seq j = [] → ((G.neighborFinset v \ C.Rt) ∩ L.block j).card ≤ 1) := by
    intro j
    have hun : L.seq j = [] → ((G.neighborFinset v \ C.Rt) ∩ L.block j).card ≤ 1 := by
      intro hj
      refine le_trans (Finset.card_le_card ?_) ((hA6c L hmin j hj).2.2 v hvout)
      intro x; simp only [Finset.mem_inter, Finset.mem_sdiff]; tauto
    refine ⟨?_, hun⟩
    by_cases hj : L.seq j = []
    · exact (hun hj).trans (by omega)
    have hblock : L.block j = (L.seq j).toFinset := by simp [PL.block, hj]
    obtain ⟨hle3, h3⟩ := h42b L hmin v hvout j
    have hsub1 : (G.neighborFinset v \ C.Rt) ∩ L.block j ⊆
        G.neighborFinset v ∩ (L.seq j).toFinset := by
      rw [hblock]; intro x; simp only [Finset.mem_inter, Finset.mem_sdiff]; tauto
    rcases (by omega : (G.neighborFinset v ∩ (L.seq j).toFinset).card ≤ 2 ∨
        (G.neighborFinset v ∩ (L.seq j).toFinset).card = 3) with h | h
    · exact (Finset.card_le_card hsub1).trans (h.trans (by omega))
    obtain ⟨m, hwin, -⟩ := h3 h
    obtain ⟨u₂, hu₂⟩ := rtilde_get_of_lt (show m < (L.seq j).length by
      have := hwin.2.1; omega)
    obtain ⟨L', hflip⟩ := hF0e L v j m hvout hwin
    have hu₂N : u₂ ∈ G.neighborFinset v ∩ (L.seq j).toFinset := by
      rw [Finset.mem_inter, SimpleGraph.mem_neighborFinset, List.mem_toFinset]
      exact ⟨hwin.2.2 m (by omega) (by omega) u₂ hu₂, List.mem_of_getElem? hu₂⟩
    by_cases hu₂R : u₂ ∈ C.Rt
    · have hsub2 : (G.neighborFinset v \ C.Rt) ∩ L.block j ⊆
          (G.neighborFinset v ∩ (L.seq j).toFinset).erase u₂ := by
        intro x hx
        refine Finset.mem_erase.mpr ⟨?_, hsub1 hx⟩
        rintro rfl
        exact (Finset.mem_sdiff.mp (Finset.mem_inter.mp hx).1).2 hu₂R
      have := Finset.card_le_card hsub2
      rw [Finset.card_erase_of_mem hu₂N, h] at this
      omega
    · -- the flip is not proper, so `u₂` is treacherous
      have hnp : ¬ ∃ w ∈ (O.tau L).erase v, G.Adj u₂ w := by
        intro hex
        have hstep : PL.Step O.i (!O.b0) v L L' := ⟨hmin, hunres, j, m, hflip, hvτ, u₂, hu₂, hex⟩
        have hsm : PL.StepMod O.i O.b0 {C.v1, C.v2} L L' := by
          refine ⟨_, v, hstep, ?_, hW⟩
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
          exact ⟨hvne1, hvne2⟩
        have hL' : O.RelMod {C.v1, C.v2} C.L2 L' := Relation.ReflTransGen.tail hL hsm
        obtain ⟨hc1, -⟩ := h46c L L' v j m O.i (!O.b0) u₂ hmin hunres hflip hu₂ hvτ
        have hu₂τ : u₂ ∈ O.tau L' := by
          show u₂ ∈ L'.cl O.i (!O.b0)
          rw [(hc1 hex).1]; exact Finset.mem_insert_self _ _
        have hu₂V := rtilde_mem_of_get hu₂
        apply hu₂R
        refine Opt.mem_Rt.mpr ⟨L', hL', hu₂τ, ?_, ?_⟩
        · rintro rfl; exact not_mem_verts_of_mem_cl hv1L hu₂V
        · rintro rfl; exact not_mem_verts_of_mem_cl hv2L hu₂V
      have htr := (hT0 L hLc v hvτ L' j m u₂ hflip hu₂).mp hnp
      have hu₂Z : u₂ ∈ Z ∩ L.block j := by
        rw [Finset.mem_inter, hZ, hblock, List.mem_toFinset]
        exact ⟨⟨htr, hu₂R⟩, List.mem_of_getElem? hu₂⟩
      have h1 : 1 ≤ (Z ∩ L.block j).card := Finset.card_pos.mpr ⟨_, hu₂Z⟩
      have := Finset.card_le_card hsub1
      omega
  have hsum := rtilde_sum_le
    (fun j => ((G.neighborFinset v \ C.Rt) ∩ L.block j).card - (Z ∩ L.block j).card) O.i
    (fun j => by have := (hcj j).1; omega)
    (by have := (hcj O.i).2 hunres; omega)
  have hsum2 : ∑ j, ((G.neighborFinset v \ C.Rt) ∩ L.block j).card ≤
      ∑ j, (((G.neighborFinset v \ C.Rt) ∩ L.block j).card - (Z ∩ L.block j).card) +
      ∑ j, (Z ∩ L.block j).card := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_le_sum (fun j _ => by omega)
  have hZle : (Z ∩ L.verts).card ≤ Z.card := Finset.card_le_card Finset.inter_subset_left
  have hsplitV := Finset.card_inter_add_card_sdiff (G.neighborFinset v \ C.Rt) L.verts
  have hdeg := S.hdeg v
  have hsplit := Finset.card_inter_add_card_sdiff (G.neighborFinset v) C.Rt
  rw [G.card_neighborFinset_eq_degree] at hsplit
  unfold degIn
  omega

theorem claim4_13 (S : Setting G P) {O : Opt G P} (hD9 : ClaimD9 O) (C : Choice12 O)
    (hD12a : ClaimD12a C) (hA3 : ClaimA3 G P) (hA6c : ClaimA6cor G P) (h42b : Claim4_2b G P)
    (h44 : Claim4_4 G P) (h44d : Claim4_4d G P) (h46c : Claim4_6c G P) (h49 : Claim4_9 G P)
    (hT0 : ClaimT0 O) (hF0e : ClaimF0exists G P) : Claim4_13 C := by
  intro L hL v hvR hvout
  exact rtilde_413_core S hD9 C hD12a hA3 hA6c h42b h44 h44d h46c h49 hT0 hF0e L hL v hvR hvout
    _ (fun u => by simp)

/-! ## Claim 4.14 -/

theorem claim4_14 (S : Setting G P) {O : Opt G P} (hD9 : ClaimD9 O) (C : Choice12 O)
    (hD12a : ClaimD12a C) (hT1 : ClaimT1 O) (h413 : Claim4_13 C) : Claim4_14 C := by
  classical
  have hL2 := hD12a.2.1
  have hτ := rtilde_tau_card O hD9 hL2
  let Bad : Finset V := (O.tau C.L2).filter (fun v => ∃ u, O.Treach C.L2 u v)
  have hBad : Bad.card ≤ 2 * (k - 1) := by
    refine le_trans (Finset.card_le_card_of_injOn
      (fun v => if h : ∃ u, O.Treach C.L2 u v then h.choose else v) ?_ ?_) (hT1 C.L2 hL2).2
    · intro v hv
      have hv' : ∃ u, O.Treach C.L2 u v := (Finset.mem_filter.mp hv).2
      simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq, dif_pos hv']
      exact ⟨v, hv'.choose_spec⟩
    · intro v hv v' hv' heq
      have h1 : ∃ u, O.Treach C.L2 u v := (Finset.mem_filter.mp hv).2
      have h2 : ∃ u, O.Treach C.L2 u v' := (Finset.mem_filter.mp hv').2
      simp only [dif_pos h1, dif_pos h2] at heq
      have t1 := h1.choose_spec
      have t2 := h2.choose_spec
      rw [heq] at t1
      obtain ⟨hv'τ, hadj⟩ := rtilde_treach_tau t2
      exact (rtilde_treach_unique t1 hv'τ hadj).symm
  have hcardX : (({C.v1, C.v2} : Finset V) ∪ Bad).card ≤ 2 + 2 * (k - 1) :=
    (Finset.card_union_le _ _).trans (by
      have := Finset.card_le_two (a := C.v1) (b := C.v2); omega)
  have hk := S.hk
  have hsd := Finset.card_le_card_sdiff_add_card (s := O.tau C.L2)
    (t := ({C.v1, C.v2} : Finset V) ∪ Bad)
  obtain ⟨v, hv⟩ := Finset.card_pos.mp (by omega :
    0 < (O.tau C.L2 \ (({C.v1, C.v2} : Finset V) ∪ Bad)).card)
  simp only [Finset.mem_sdiff, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
    not_or] at hv
  obtain ⟨hvτ, ⟨hv1, hv2⟩, hvBad⟩ := hv
  have hvR : v ∈ C.Rt := Opt.mem_Rt.mpr ⟨C.L2, Relation.ReflTransGen.refl, hvτ, hv1, hv2⟩
  have h := h413 C.L2 Relation.ReflTransGen.refl v hvR (not_mem_verts_of_mem_cl hvτ)
  have hz : (Finset.univ.filter (fun u => O.Treach C.L2 u v ∧ u ∉ C.Rt)).card = 0 := by
    rw [Finset.card_eq_zero]
    refine Finset.eq_empty_of_forall_notMem (fun u hu => ?_)
    exact hvBad (Finset.mem_filter.mpr ⟨hvτ, u, (Finset.mem_filter.mp hu).2.1⟩)
  have hsub : G.neighborFinset v ∩ C.Rt ⊆ C.Rt.erase v := by
    intro x hx
    rw [Finset.mem_inter, SimpleGraph.mem_neighborFinset] at hx
    exact Finset.mem_erase.mpr ⟨fun h => hx.1.ne h.symm, hx.2⟩
  have := Finset.card_le_card hsub
  rw [Finset.card_erase_of_mem hvR] at this
  unfold degIn at h
  unfold Claim4_14
  omega

/-! ## All choices -/

theorem claimChoice (S : Setting G P) (O : Opt G P) (hC12 : ClaimChoice12 O)
    (h414 : ∀ C : Choice12 O, Claim4_14 C) : ClaimChoice O := by
  classical
  obtain ⟨C⟩ := hC12
  have hne : C.Rt.Nonempty := Finset.card_pos.mp (by
    have := h414 C; have := S.hk; unfold Claim4_14 at *; omega)
  obtain ⟨v3, hv3, hmin⟩ := Finset.exists_min_image C.Rt (degIn G C.Rt) hne
  obtain ⟨L3, hL3, hv3τ, h1, h2⟩ := Opt.mem_Rt.mp hv3
  exact ⟨⟨C, L3, v3, hL3, hv3τ, h1, h2, hmin⟩⟩

/-! ## D12 derived facts, second part -/

theorem claimD12b (S : Setting G P) {O : Opt G P} (hM2 : ClaimM2 G P) (C : Choice O) :
    ClaimD12b C := by
  obtain ⟨hr23, -, hmono, -⟩ := hM2 _ _ _ _ _ C.rel3
  obtain ⟨hr12, -, -, -⟩ := hM2 _ _ _ _ _ C.rel2
  refine ⟨Relation.ReflTransGen.trans C.rel1 (Relation.ReflTransGen.trans hr12 hr23),
    Opt.mem_Rt.mpr ⟨C.L3, C.rel3, C.mem3, C.ne31, C.ne32⟩, ?_, hmono {C.v2} (by simp)⟩
  exact Relation.ReflTransGen.trans C.rel2 (hmono {C.v1} (by simp))

/-! ## Claims 4.17–4.20 -/

theorem rtilde_Lof_class {O : Opt G P} (C : Choice O) (hD12a : ClaimD12a C.toChoice12)
    (hD12b : ClaimD12b C) (a : Fin 3) : O.InClass (C.Lof a) := by
  fin_cases a
  · exact C.rel1
  · exact hD12a.2.1
  · exact hD12b.1

theorem rtilde_mem_Z {O : Opt G P} (C : Choice O) (a : Fin 3) (u : V) :
    u ∈ C.Z a ↔ O.Treach (C.Lof a) u (C.vof a) ∧ u ∉ C.Rt := by
  unfold Choice.Z
  simp

theorem claim4_17 (S : Setting G P) {O : Opt G P} (C : Choice O)
    (hD12a : ClaimD12a C.toChoice12) (hD12b : ClaimD12b C) (h416 : Claim4_16 O)
    (h49 : Claim4_9 G P) : Claim4_17 C := by
  intro a u htr
  have hcls := rtilde_Lof_class C hD12a hD12b
  obtain ⟨hvτ, huv⟩ := rtilde_treach_tau htr
  refine ⟨?_, ?_⟩
  · intro c hac hadj
    have hrel : O.RelMod {C.vof a} (C.Lof a) (C.Lof c) ∧ C.vof c ∈ O.tau (C.Lof c) ∧
        C.vof c ≠ C.vof a := by
      fin_cases a <;> fin_cases c <;> simp [Fin.lt_def] at hac
      · exact ⟨C.rel2, C.mem2, C.ne12⟩
      · exact ⟨hD12b.2.2.1, C.mem3, C.ne31⟩
      · exact ⟨hD12b.2.2.2, C.mem3, C.ne32⟩
    have htr' := (h416 _ (hcls a) _ hvτ u htr _ hrel.1).2
    exact hrel.2.2 (rtilde_treach_unique htr' hrel.2.1 hadj)
  · intro huS
    have hvT : C.vof a ∈ O.Tt := mem_tl.mpr ⟨_, hcls a, hvτ⟩
    exact (h49 O.L0 O.i O.minimal O.unres O.b0).2 u huS _ hvT huv

theorem claim4_18 (S : Setting G P) {O : Opt G P} (C : Choice O)
    (hD12a : ClaimD12a C.toChoice12) (h416 : Claim4_16 O) (hM2 : ClaimM2 G P) :
    Claim4_18 C := by
  intro a ha u htr huR
  obtain ⟨L, hL, huτ, -, -⟩ := Opt.mem_Rt.mp huR
  obtain ⟨-, -, hmono, -⟩ := hM2 _ _ _ _ _ hL
  have hrel : O.InClass (C.Lof a) ∧ O.RelMod {C.vof a} (C.Lof a) L := by
    rcases (by omega : a = 0 ∨ a = 1) with rfl | rfl
    · exact ⟨C.rel1, Relation.ReflTransGen.trans C.rel2 (hmono {C.v1} (by simp))⟩
    · exact ⟨hD12a.2.1, hmono {C.v2} (by simp)⟩
  obtain ⟨hvτ, -⟩ := rtilde_treach_tau htr
  have := (h416 _ hrel.1 _ hvτ u htr L hrel.2).2
  exact not_mem_verts_of_mem_cl huτ (rtilde_treach_mem_verts this)

theorem rtilde_xi_le_theta {O : Opt G P} (C : Choice O) (a : Fin 3) :
    C.ξ a ≤ O.θ (C.Lof a) (C.vof a) := by
  unfold Choice.ξ Opt.θ PL.theta
  apply Finset.card_le_card
  intro u hu
  rw [rtilde_mem_Z] at hu
  simpa using hu.1

theorem rtilde_theta_le_xi {O : Opt G P} (C : Choice O) (a : Fin 3)
    (h : ∀ u, O.Treach (C.Lof a) u (C.vof a) → u ∉ C.Rt) :
    O.θ (C.Lof a) (C.vof a) ≤ C.ξ a := by
  unfold Choice.ξ Opt.θ PL.theta
  apply Finset.card_le_card
  intro u hu
  rw [rtilde_mem_Z]
  have hu' : O.Treach (C.Lof a) u (C.vof a) := by simpa using hu
  exact ⟨hu', h u hu'⟩

theorem claim4_19 (S : Setting G P) {O : Opt G P} (C : Choice O)
    (hD12a : ClaimD12a C.toChoice12) (hD12b : ClaimD12b C) (h418 : Claim4_18 C) :
    Claim4_19 C := by
  have e0 := rtilde_theta_le_xi C 0 (h418 0 (by decide))
  have e1 := rtilde_theta_le_xi C 1 (h418 1 (by decide))
  have x1 := rtilde_xi_le_theta C 1
  have x2 := rtilde_xi_le_theta C 2
  have m1 : O.θ C.L2 C.v2 ≤ O.θ C.L1 C.v1 := C.max1 _ _ hD12a.2.1 C.mem2
  have m2 : O.θ C.L3 C.v3 ≤ O.θ C.L2 C.v2 := C.max2 _ _ hD12b.2.2.1 C.mem3 C.ne31
  change O.θ C.L1 C.v1 ≤ C.ξ 0 at e0
  change O.θ C.L2 C.v2 ≤ C.ξ 1 at e1
  change C.ξ 1 ≤ O.θ C.L2 C.v2 at x1
  change C.ξ 2 ≤ O.θ C.L3 C.v3 at x2
  constructor <;> omega

theorem claim4_20 (h41 : EgawaKKY.{u}) (S : Setting G P) {O : Opt G P} (C : Choice O)
    (hD12b : ClaimD12b C) (h413 : Claim4_13 C.toChoice12) (h414 : Claim4_14 C.toChoice12) :
    Claim4_20 C := by
  classical
  intro hlt
  have h : 3 * k ≤ degIn G C.Rt C.v3 +
      (Finset.univ.filter (fun u => O.Treach C.L3 u C.v3 ∧ u ∉ C.Rt)).card + 1 :=
    h413 C.L3 C.rel3 C.v3 hD12b.2.1 (not_mem_verts_of_mem_cl C.mem3)
  have hξ : (Finset.univ.filter (fun u => O.Treach C.L3 u C.v3 ∧ u ∉ C.Rt)).card ≤
      C.ξ 2 := by
    unfold Choice.ξ
    apply Finset.card_le_card
    intro u hu
    rw [rtilde_mem_Z]
    exact ⟨(Finset.mem_filter.mp hu).2.1, (Finset.mem_filter.mp hu).2.2⟩
  have h3k : 3 * k ≤ C.Rt.card := h414
  by_cases hbig : 4 * k + 3 ≤ C.Rt.card + 3 * C.ξ 2
  · exact Or.inl hbig
  · refine Or.inr (kLinked_induce_of_egawaKKY h41 G C.Rt k (degIn G C.Rt C.v3) S.hk h3k
      (fun x hx => C.min3 x hx) (fun h4 => absurd h4 (by omega)) (fun _ => by omega))

theorem claimFinal (S : Setting G P) {O : Opt G P} (C : Choice O) (h49 : Claim4_9 G P)
    (h412 : Claim4_12 O) (h414 : Claim4_14 C.toChoice12) (h417 : Claim4_17 C)
    (h419 : Claim4_19 C) (h420 : Claim4_20 C) (hD12a : ClaimD12a C.toChoice12)
    (hD12b : ClaimD12b C) : ClaimFinal C := by
  classical
  rcases h412 with hS4 | ⟨hS3, hlink⟩
  swap
  · exact ⟨O.St, by omega, hlink⟩
  have h49' := h49 O.L0 O.i O.minimal O.unres O.b0
  have hdisjST : Disjoint O.St O.Tt := h49'.1
  have hX : (terminalFinset P).card = 2 * k := terminalFinset_card_eq_two_mul k P S.hP S.hne
  have hRT : C.Rt ⊆ O.Tt := hD12a.2.2.2.2.1
  have hv1T : C.v1 ∈ O.Tt := hD12a.2.2.2.2.2.1
  have hv2T : C.v2 ∈ O.Tt := hD12a.2.2.2.2.2.2.1
  have hv1R : C.v1 ∉ C.Rt := hD12a.2.2.2.2.2.2.2.1
  have hv2R : C.v2 ∉ C.Rt := hD12a.2.2.2.2.2.2.2.2
  have hR3k : 3 * k ≤ C.Rt.card := h414
  have hord := S.hord
  have dSR : Disjoint O.St C.Rt := Finset.disjoint_of_subset_right hRT hdisjST
  have dSX : Disjoint O.St (terminalFinset P) :=
    Finset.disjoint_left.mpr (fun x hx => not_mem_terminal_of_mem_tl hx)
  have dRX : Disjoint C.Rt (terminalFinset P) :=
    Finset.disjoint_left.mpr (fun x hx => not_mem_terminal_of_mem_tl (hRT hx))
  -- first count: `|R̃| < 4k`
  have hW : Disjoint (O.St ∪ C.Rt ∪ terminalFinset P) {C.v1, C.v2} := by
    rw [Finset.disjoint_right]
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    simp only [Finset.mem_union, not_or]
    rcases hx with rfl | rfl
    · exact ⟨⟨Finset.disjoint_right.mp hdisjST hv1T, hv1R⟩, not_mem_terminal_of_mem_tl hv1T⟩
    · exact ⟨⟨Finset.disjoint_right.mp hdisjST hv2T, hv2R⟩, not_mem_terminal_of_mem_tl hv2T⟩
  have hcard1 : (O.St ∪ C.Rt ∪ terminalFinset P ∪ {C.v1, C.v2}).card =
      O.St.card + C.Rt.card + (terminalFinset P).card + 2 := by
    rw [Finset.card_union_of_disjoint hW,
      Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨dSX, dRX⟩),
      Finset.card_union_of_disjoint dSR, Finset.card_pair C.ne12.symm]
  have hle1 := Finset.card_le_univ (O.St ∪ C.Rt ∪ terminalFinset P ∪ {C.v1, C.v2})
  have hRlt : C.Rt.card < 4 * k := by omega
  rcases h420 hRlt with hbig | hlinkR
  swap
  · exact ⟨C.Rt, by omega, hlinkR⟩
  -- second count
  exfalso
  have hZ : ∀ a u, u ∈ C.Z a → u ∉ O.St ∧ u ∉ C.Rt ∧ u ∉ terminalFinset P ∧
      O.Treach (C.Lof a) u (C.vof a) := by
    intro a u hu
    rw [rtilde_mem_Z] at hu
    obtain ⟨htr, huR⟩ := hu
    refine ⟨(h417 a u htr).2, huR, ?_, htr⟩
    obtain ⟨j, m, h1, h2, hget, -⟩ := htr
    exact rtilde_internal_not_terminal h1 h2 hget
  have hZZ : ∀ a c : Fin 3, a < c → Disjoint (C.Z a) (C.Z c) := by
    intro a c hac
    rw [Finset.disjoint_left]
    intro u hua huc
    exact (h417 a u (hZ a u hua).2.2.2).1 c hac (rtilde_treach_tau (hZ c u huc).2.2.2).2
  have d2 : Disjoint (O.St ∪ C.Rt) (C.Z 0) := by
    rw [Finset.disjoint_right]; intro x hx
    simp only [Finset.mem_union, not_or]; exact ⟨(hZ _ _ hx).1, (hZ _ _ hx).2.1⟩
  have d3 : Disjoint (O.St ∪ C.Rt ∪ C.Z 0) (C.Z 1) := by
    rw [Finset.disjoint_right]; intro x hx
    simp only [Finset.mem_union, not_or]
    exact ⟨⟨(hZ _ _ hx).1, (hZ _ _ hx).2.1⟩,
      Finset.disjoint_right.mp (hZZ 0 1 (by decide)) hx⟩
  have d4 : Disjoint (O.St ∪ C.Rt ∪ C.Z 0 ∪ C.Z 1) (C.Z 2) := by
    rw [Finset.disjoint_right]; intro x hx
    simp only [Finset.mem_union, not_or]
    exact ⟨⟨⟨(hZ _ _ hx).1, (hZ _ _ hx).2.1⟩,
      Finset.disjoint_right.mp (hZZ 0 2 (by decide)) hx⟩,
      Finset.disjoint_right.mp (hZZ 1 2 (by decide)) hx⟩
  have d5 : Disjoint (O.St ∪ C.Rt ∪ C.Z 0 ∪ C.Z 1 ∪ C.Z 2) (terminalFinset P) := by
    rw [Finset.disjoint_left]; intro x hx hxX
    simp only [Finset.mem_union] at hx
    rcases hx with (((hx | hx) | hx) | hx) | hx
    · exact Finset.disjoint_left.mp dSX hx hxX
    · exact Finset.disjoint_left.mp dRX hx hxX
    · exact (hZ _ _ hx).2.2.1 hxX
    · exact (hZ _ _ hx).2.2.1 hxX
    · exact (hZ _ _ hx).2.2.1 hxX
  have hcard2 : (O.St ∪ C.Rt ∪ C.Z 0 ∪ C.Z 1 ∪ C.Z 2 ∪ terminalFinset P).card =
      O.St.card + C.Rt.card + C.ξ 0 + C.ξ 1 + C.ξ 2 + (terminalFinset P).card := by
    rw [Finset.card_union_of_disjoint d5, Finset.card_union_of_disjoint d4,
      Finset.card_union_of_disjoint d3, Finset.card_union_of_disjoint d2,
      Finset.card_union_of_disjoint dSR]
    rfl
  have hle2 := Finset.card_le_univ (O.St ∪ C.Rt ∪ C.Z 0 ∪ C.Z 1 ∪ C.Z 2 ∪ terminalFinset P)
  obtain ⟨h10, h21⟩ := h419
  omega

end TW16
end HadwigerConstant
