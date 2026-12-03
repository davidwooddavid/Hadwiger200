import HadwigerConstant.Extraction.PairPartition

/-!
# Erdos-Rubin-Taylor's induction for parts of order two

This is the list-colouring induction reproduced in the proof of paper
Lemma `ext2:small-order` (7.3). A part with a common list colour is
coloured and deleted. In the remaining case, two vertices in the same
part have disjoint lists, which verifies Hall's condition.
-/

set_option autoImplicit false

namespace HadwigerConstant.Extraction

universe u
variable {V : Type u} [DecidableEq V] {G : SimpleGraph V}

/-- The Hall case in the proof of7.3. No colour is common to every
vertex of any part. Two vertices in one part then have disjoint lists. -/
theorem pair_parts_hall (P : Finset (Finset V))
    (hsize : ∀ p ∈ P, p.card ≤ 2) (L : V → Finset ℕ)
    (hL : ∀ x ∈ P.biUnion id, P.card ≤ (L x).card)
    (hno : ∀ p ∈ P, ∀ c, ¬ ∀ x ∈ p, c ∈ L x) :
    ∀ S : Finset (P.biUnion id : Set V),
      S.card ≤ (S.biUnion (fun x => L x.val)).card := by
  classical
  let W := (P.biUnion id : Set V)
  have hpart (x : W) : ∃ p ∈ P, x.val ∈ p := Finset.mem_biUnion.mp x.property
  let part (x : W) : Finset V := (hpart x).choose
  have hpartP (x : W) : part x ∈ P := (hpart x).choose_spec.1
  have hpartx (x : W) : x.val ∈ part x := (hpart x).choose_spec.2
  have horder : (P.biUnion id).card ≤ 2 * P.card := by
    calc
      _ ≤ ∑ p ∈ P, p.card := Finset.card_biUnion_le
      _ ≤ ∑ _p ∈ P, 2 := Finset.sum_le_sum hsize
      _ = _ := by simp [Nat.mul_comm]
  intro S
  by_cases hsmall : S.card ≤ P.card
  · by_cases hempty : S = ∅
    · simp [hempty]
    · obtain ⟨x, hx⟩ := Finset.nonempty_iff_ne_empty.mpr hempty
      exact hsmall.trans ((hL x.val x.property).trans
        (Finset.card_le_card (Finset.subset_biUnion_of_mem (fun z : W => L z.val) hx)))
  · have hlarge : P.card < S.card := by omega
    obtain ⟨x, hx, y, hy, hxy, hsame⟩ :=
      Finset.exists_ne_map_eq_of_card_lt_of_maps_to hlarge
        (fun z _ => hpartP z)
    have hxyp : ({x.val, y.val} : Finset V) ⊆ part x := by
      intro z hz
      rcases (show z = x.val ∨ z = y.val by simpa using hz) with rfl | rfl
      · exact hpartx x
      · exact hsame ▸ hpartx y
    have hne : x.val ≠ y.val := fun he => hxy (Subtype.ext he)
    have hpaircard : ({x.val, y.val} : Finset V).card = 2 := by simp [hne]
    have hpartEq : part x = {x.val, y.val} :=
      (Finset.eq_of_subset_of_card_le hxyp (by rw [hpaircard]; exact hsize _ (hpartP x))).symm
    have hdisjoint : Disjoint (L x.val) (L y.val) := by
      apply Finset.disjoint_left.mpr
      intro c hcx hcy
      apply hno (part x) (hpartP x) c
      intro z hz
      rw [hpartEq] at hz
      rcases (show z = x.val ∨ z = y.val by simpa using hz) with rfl | rfl
      · exact hcx
      · exact hcy
    have hLists : L x.val ∪ L y.val ⊆ S.biUnion (fun z => L z.val) :=
      Finset.union_subset (Finset.subset_biUnion_of_mem (fun z : W => L z.val) hx)
        (Finset.subset_biUnion_of_mem (fun z : W => L z.val) hy)
    have hScard : S.card ≤ 2 * P.card := by
      have hs := Finset.card_le_univ S
      have hw : Fintype.card W = (P.biUnion id).card := Fintype.card_coe _
      exact hs.trans (hw.le.trans horder)
    have hlx := hL x.val x.property
    have hly := hL y.val y.property
    have hcardLists := Finset.card_union_of_disjoint hdisjoint
    have hUnion := Finset.card_le_card hLists
    omega

/-- The Erdos-Rubin-Taylor induction used in7.3. A graph whose vertices
are partitioned into q independent parts of order at most two is
q-choosable. The total colour function is explicit off the finite union. -/
theorem colorable_pair_parts (G : SimpleGraph V) :
    ∀ P : Finset (Finset V),
      (∀ p ∈ P, p.Nonempty) → (∀ p ∈ P, p.card ≤ 2) →
      (∀ p ∈ P, G.IsIndepSet (p : Set V)) →
      ∀ L : V → Finset ℕ, (∀ x ∈ P.biUnion id, P.card ≤ (L x).card) →
      ∃ g : V → ℕ, IsPartialColoring G L (P.biUnion id) g := by
  classical
  intro P
  induction P using Finset.strongInductionOn with
  | _ P ih =>
    intro hnonempty hsize hind L hL
    by_cases hcommon : ∃ p ∈ P, ∃ c, ∀ x ∈ p, c ∈ L x
    · obtain ⟨p, hp, c, hc⟩ := hcommon
      have hsmaller : P.erase p ⊂ P := Finset.erase_ssubset hp
      let M (x : V) := (L x).erase c
      have hsub : (P.erase p).biUnion id ⊆ P.biUnion id := by
        intro x hx
        obtain ⟨q, hq, hxq⟩ := Finset.mem_biUnion.mp hx
        exact Finset.mem_biUnion.mpr ⟨q, (Finset.mem_erase.mp hq).2, hxq⟩
      have hM : ∀ x ∈ (P.erase p).biUnion id, (P.erase p).card ≤ (M x).card := by
        intro x hx
        have hlist := hL x (hsub hx)
        have he := Finset.pred_card_le_card_erase (s := L x) (a := c)
        rw [Finset.card_erase_of_mem hp]
        dsimp [M]
        omega
      obtain ⟨g, hg⟩ := ih (P.erase p) hsmaller
        (fun q hq => hnonempty q (Finset.mem_erase.mp hq).2)
        (fun q hq => hsize q (Finset.mem_erase.mp hq).2)
        (fun q hq => hind q (Finset.mem_erase.mp hq).2) M hM
      have hcover : P.biUnion id = p ∪ (P.erase p).biUnion id := by
        simpa only [Finset.insert_erase hp, id_eq] using
          (Finset.biUnion_insert (s := P.erase p) (t := id) (a := p))
      have hgnot : ∀ x ∈ (P.erase p).biUnion id, g x ≠ c := by
        intro x hx heq
        have hmem := (Finset.mem_erase.mp (hg.1 x hx)).1
        exact hmem heq
      let f (x : V) := if x ∈ p then c else g x
      have hrest : ∀ x ∈ P.biUnion id, x ∉ p → x ∈ (P.erase p).biUnion id := by
        intro x hx hxp
        rw [hcover] at hx
        exact (Finset.mem_union.mp hx).resolve_left hxp
      refine ⟨f, ⟨?_, ?_⟩⟩
      · intro x hx
        by_cases hxp : x ∈ p
        · simpa only [f, if_pos hxp] using hc x hxp
        · have hxrest := hrest x hx hxp
          have hmem := (Finset.mem_erase.mp (hg.1 x hxrest)).2
          simpa only [f, if_neg hxp] using hmem
      · intro x hx y hy hxy heq
        by_cases hxp : x ∈ p
        · by_cases hyp : y ∈ p
          · exact hind p hp hxp hyp hxy.ne hxy
          · have hyrest := hrest y hy hyp
            apply hgnot y hyrest
            simpa only [f, if_pos hxp, if_neg hyp] using heq.symm
        · have hxrest := hrest x hx hxp
          by_cases hyp : y ∈ p
          · apply hgnot x hxrest
            simpa only [f, if_neg hxp, if_pos hyp] using heq
          · apply hg.2 x hxrest y (hrest y hy hyp) hxy
            simpa only [f, if_neg hxp, if_neg hyp] using heq
    · have hno : ∀ p ∈ P, ∀ c, ¬ ∀ x ∈ p, c ∈ L x := by
        intro p hp c hc
        exact hcommon ⟨p, hp, c, hc⟩
      obtain ⟨d, hd, hdL⟩ :=
        (Finset.all_card_le_biUnion_card_iff_existsInjective' (fun x : (P.biUnion id : Set V) => L x.val)).mp
          (pair_parts_hall P hsize L hL hno)
      let g (x : V) := if hx : x ∈ P.biUnion id then d ⟨x, hx⟩ else 0
      refine ⟨g, ⟨?_, ?_⟩⟩
      · intro x hx
        simpa only [g, dif_pos hx] using hdL ⟨x, hx⟩
      · intro x hx y hy hxy heq
        have he : d ⟨x, hx⟩ = d ⟨y, hy⟩ := by
          simpa only [g, dif_pos hx, dif_pos hy] using heq
        exact hxy.ne (congrArg Subtype.val (hd he))

end HadwigerConstant.Extraction
