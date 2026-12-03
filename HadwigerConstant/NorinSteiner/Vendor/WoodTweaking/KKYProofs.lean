import HadwigerConstant.NorinSteiner.Vendor.WoodTweaking.KKYDefs

/-!
# Kawarabayashi–Kostochka–Yu, upper bound: proofs of the claims

Proofs of the claim `Prop`s of `HadwigerConstant/KKYDefs.lean`, following
`HadwigerConstant/KKY_blueprint.md`.  No `sorry`.

* `claimHall` (§3, Hall's theorem with `u − 1` dummy vertices);
* `lemma31` (§4; from `Setting` and `ClaimHall`);
* `lemma32` (§6; uses only `Opt`, the swaps (S1)–(S3) and Fact D; the count is done
  block by block: `deg s + deg z ≤ (n − |X|) + Σ_{j≠i₀}(|X_j| + 2) + 2 = n + 2k − 4`);
* `claim34self`, `claim34open`, `claim34mid`, `claim35` (§7; `Opt` only);
* `claimXcard`, `claimDoubleCount` (§7; distinct terminals);
* `claimConfigExists`, `lemma33` (under `Setting`);
* `egawaKKY : EgawaKKY` (via `egawaKKY_of_fine_claims`).

Swap machinery (§5): `Config.ofSlots` builds a configuration from a slot function
`Fin k → Bool → V`; `Config.replace` (S1), `Config.swap` (S2), `Config.midSwap` (S3),
`Link.Max.no_cn`/`no_cn2` (S4); `Config.Opt.not_better1/2` turn a modified configuration
into an inequality between per-pair contributions.
-/

namespace HadwigerConstant
namespace KKY

open HadwigerLean HadwigerLean.Linkedness
open HadwigerConstant.TW16 (EgawaKKY degIn term)

set_option linter.unusedSectionVars false

universe u

variable {V : Type u} [Fintype V] [DecidableEq V]

/-! ## Generic sum helpers -/

section Helpers

theorem sum_insert_le' {α : Type*} [DecidableEq α] (f : α → ℕ) (a : α) (s : Finset α) :
    ∑ x ∈ insert a s, f x ≤ f a + ∑ x ∈ s, f x := by
  by_cases h : a ∈ s
  · rw [Finset.insert_eq_of_mem h]; omega
  · rw [Finset.sum_insert h]

theorem sum_union_le' {α : Type*} [DecidableEq α] (f : α → ℕ) (s t : Finset α) :
    ∑ x ∈ s ∪ t, f x ≤ ∑ x ∈ s, f x + ∑ x ∈ t, f x := by
  have := Finset.sum_union_inter (s₁ := s) (s₂ := t) (f := f)
  omega

theorem sum_pair_le {α : Type*} [DecidableEq α] (f : α → ℕ) (a b : α) :
    ∑ x ∈ ({a, b} : Finset α), f x ≤ f a + f b := by
  refine (sum_insert_le' f a {b}).trans ?_
  simp

theorem sum_change1 {ι : Type*} [DecidableEq ι] {s : Finset ι} {f g : ι → ℕ} {a : ι}
    (ha : a ∈ s) (h : ∀ i ∈ s, i ≠ a → f i = g i) :
    ∑ i ∈ s, f i + g a = ∑ i ∈ s, g i + f a := by
  have h1 : f a + ∑ i ∈ s.erase a, f i = ∑ i ∈ s, f i := Finset.add_sum_erase s f ha
  have h2 : g a + ∑ i ∈ s.erase a, g i = ∑ i ∈ s, g i := Finset.add_sum_erase s g ha
  have h3 : ∑ i ∈ s.erase a, f i = ∑ i ∈ s.erase a, g i :=
    Finset.sum_congr rfl (fun i hi => h i (Finset.mem_of_mem_erase hi)
      (Finset.ne_of_mem_erase hi))
  omega

theorem sum_change2 {ι : Type*} [DecidableEq ι] {s : Finset ι} {f g : ι → ℕ} {a b : ι}
    (ha : a ∈ s) (hb : b ∈ s) (hab : a ≠ b) (h : ∀ i ∈ s, i ≠ a → i ≠ b → f i = g i) :
    ∑ i ∈ s, f i + g a + g b = ∑ i ∈ s, g i + f a + f b := by
  have hb' : b ∈ s.erase a := Finset.mem_erase.mpr ⟨hab.symm, hb⟩
  have h1 : f a + ∑ i ∈ s.erase a, f i = ∑ i ∈ s, f i := Finset.add_sum_erase s f ha
  have h2 : g a + ∑ i ∈ s.erase a, g i = ∑ i ∈ s, g i := Finset.add_sum_erase s g ha
  have h1' : f b + ∑ i ∈ (s.erase a).erase b, f i = ∑ i ∈ s.erase a, f i :=
    Finset.add_sum_erase _ f hb'
  have h2' : g b + ∑ i ∈ (s.erase a).erase b, g i = ∑ i ∈ s.erase a, g i :=
    Finset.add_sum_erase _ g hb'
  have h3 : ∑ i ∈ (s.erase a).erase b, f i = ∑ i ∈ (s.erase a).erase b, g i :=
    Finset.sum_congr rfl (fun i hi => h i (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hi))
      (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hi)) (Finset.ne_of_mem_erase hi))
  omega

theorem ite_le_one (p : Prop) [Decidable p] : (if p then 1 else 0 : ℕ) ≤ 1 := by
  split_ifs <;> simp

theorem ite_add_le_one {p q : Prop} [Decidable p] [Decidable q] (h : ¬ (p ∧ q)) :
    (if p then 1 else 0 : ℕ) + (if q then 1 else 0) ≤ 1 := by
  split_ifs <;> simp_all

theorem ite_of_neg {p : Prop} [Decidable p] (h : ¬ p) : (if p then 1 else 0 : ℕ) = 0 := by
  simp [h]

theorem ite_of_pos {p : Prop} [Decidable p] (h : p) : (if p then 1 else 0 : ℕ) = 1 := by
  simp [h]

end Helpers

section Basic

variable {G : SimpleGraph V} [DecidableRel G.Adj] {k : ℕ} {P : IndexedPairs (Fin k) V}

theorem degIn_eq_sum (A : Finset V) (x : V) :
    degIn G A x = ∑ y ∈ A, if G.Adj x y then 1 else 0 := by
  unfold degIn
  rw [← Finset.card_filter]
  congr 1
  ext y
  simp [and_comm]

/-- Symmetric double counting. -/
theorem sum_degIn_comm (A B : Finset V) :
    ∑ x ∈ A, degIn G B x = ∑ v ∈ B, degIn G A v := by
  simp only [degIn_eq_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun x _ => ?_
  simp [G.adj_comm]

theorem degIn_le_card (A : Finset V) (x : V) : degIn G A x ≤ A.card :=
  Finset.card_le_card Finset.inter_subset_right

/-! ### Blocks -/

theorem Link.mid_none_of_adj (L : Link G P) {j : Fin k} (hj : G.Adj (P.start j) (P.finish j)) :
    L.mid j = none := by
  rcases hm : L.mid j with _ | y
  · rfl
  · exact absurd hj (L.ok j y hm).1

theorem Config.mem_pathList_of_mem_Xb (c : Config G P) {j : Fin k} {x : V}
    (hx : x ∈ c.Xb j) : x ∈ c.pathList j := by
  unfold Config.Xb at hx
  unfold Config.pathList
  by_cases ha : G.Adj (P.start j) (P.finish j)
  · have hm := c.link.mid_none_of_adj ha
    have ho : ¬ c.link.IsOpen j := fun h => h.1 ha
    rw [if_neg ho, hm] at hx
    rw [if_pos ha]
    simpa using hx
  · rw [if_neg ha]
    rcases hm : c.link.mid j with _ | y
    · have ho : c.link.IsOpen j := ⟨ha, hm⟩
      rw [if_pos ho, hm] at hx
      simp only [Option.toFinset_none, Finset.union_empty, Finset.mem_union,
        Finset.mem_insert, Finset.mem_singleton] at hx
      simp only [Option.elim, List.mem_cons, List.not_mem_nil, or_false]
      tauto
    · have ho : ¬ c.link.IsOpen j := fun h => by have h2 := h.2; simp [hm] at h2
      rw [if_neg ho, hm] at hx
      simp only [Option.toFinset_some, Finset.union_empty, Finset.mem_union,
        Finset.mem_insert, Finset.mem_singleton] at hx
      simp only [Option.elim, List.mem_cons, List.not_mem_nil, or_false]
      tauto

theorem Config.Xb_disjoint (c : Config G P) (hP : P.DisjointTerminals) {i j : Fin k}
    (hij : i ≠ j) : Disjoint (c.Xb i) (c.Xb j) :=
  Finset.disjoint_left.mpr fun _ hi hj =>
    c.pathList_disj hP hij (c.mem_pathList_of_mem_Xb hi) (c.mem_pathList_of_mem_Xb hj)

theorem Config.Xb_open (c : Config G P) {j : Fin k} (hj : c.link.IsOpen j) :
    c.Xb j = {P.start j, P.finish j, c.z j, c.z' j} := by
  unfold Config.Xb
  rw [if_pos hj, hj.2]
  ext x; simp; tauto

theorem Config.Xb_mid (c : Config G P) {j : Fin k} {y : V} (hy : c.link.mid j = some y) :
    c.Xb j = {P.start j, P.finish j, y} := by
  have ho : ¬ c.link.IsOpen j := fun h => by have h2 := h.2; simp [hy] at h2
  unfold Config.Xb
  rw [if_neg ho, hy]
  ext x; simp

theorem Config.Xb_direct (c : Config G P) {j : Fin k} (hj : G.Adj (P.start j) (P.finish j)) :
    c.Xb j = {P.start j, P.finish j} := by
  have ho : ¬ c.link.IsOpen j := fun h => h.1 hj
  unfold Config.Xb
  rw [if_neg ho, c.link.mid_none_of_adj hj]
  simp

theorem Config.Xb_card (c : Config G P) (hne : ∀ i, P.start i ≠ P.finish i) (j : Fin k) :
    (c.Xb j).card = (if c.link.IsOpen j then 4 else 0) +
      (if (c.link.mid j).isSome then 3 else 0) +
      (if G.Adj (P.start j) (P.finish j) then 2 else 0) := by
  have hs := start_mem_terminalFinset P j
  have ht := finish_mem_terminalFinset P j
  by_cases ha : G.Adj (P.start j) (P.finish j)
  · have hm := c.link.mid_none_of_adj ha
    have ho : ¬ c.link.IsOpen j := fun h => h.1 ha
    rw [c.Xb_direct ha, if_neg ho, hm, if_pos ha]
    simp [Finset.card_pair (hne j)]
  · rcases hm : c.link.mid j with _ | y
    · have ho : c.link.IsOpen j := ⟨ha, hm⟩
      obtain ⟨hz, hz', hzz⟩ := c.zM j ho
      rw [c.Xb_open ho, if_pos ho, if_neg ha]
      have e1 : P.start j ≠ c.z j := fun e => hz (e ▸ hs)
      have e2 : P.start j ≠ c.z' j := fun e => hz' (e ▸ hs)
      have e3 : P.finish j ≠ c.z j := fun e => hz (e ▸ ht)
      have e4 : P.finish j ≠ c.z' j := fun e => hz' (e ▸ ht)
      rw [Finset.card_insert_of_notMem (by simp [hne j, e1, e2]),
        Finset.card_insert_of_notMem (by simp [e3, e4]), Finset.card_pair hzz]
      simp
    · have ho : ¬ c.link.IsOpen j := fun h => by have h2 := h.2; simp [hm] at h2
      obtain ⟨-, hy, -, -⟩ := c.link.ok j y hm
      have e1 : P.start j ≠ y := fun e => hy (e ▸ hs)
      have e3 : P.finish j ≠ y := fun e => hy (e ▸ ht)
      rw [c.Xb_mid hm, if_neg ho, if_neg ha]
      rw [Finset.card_insert_of_notMem (by simp [hne j, e1]), Finset.card_pair e3]
      simp

theorem Config.Xall_card_eq_sum (c : Config G P) (hP : P.DisjointTerminals) :
    c.Xall.card = ∑ j, (c.Xb j).card := by
  unfold Config.Xall
  rw [Finset.card_biUnion]
  intro i _ j _ hij
  exact c.Xb_disjoint hP hij

theorem Config.Xall_card (c : Config G P) (hP : P.DisjointTerminals)
    (hne : ∀ i, P.start i ≠ P.finish i) :
    c.Xall.card = 4 * c.link.opens.card + 3 * c.link.mids.card + 2 * (directs G P).card := by
  rw [c.Xall_card_eq_sum hP]
  simp only [c.Xb_card hne, Finset.sum_add_distrib, Link.opens, Link.mids, directs]
  simp only [← Finset.sum_filter, Finset.sum_const, smul_eq_mul]
  ring

theorem claimXcard (hP : P.DisjointTerminals) (hne : ∀ i, P.start i ≠ P.finish i) :
    ClaimXcard G P := by
  intro c
  refine ⟨c.Xall_card hP hne, fun i0 hi0 => ?_⟩
  rw [c.Xb_card hne, if_pos hi0, if_neg (by simp [hi0.2]), if_neg hi0.1]

theorem degIn_biUnion (s : Finset (Fin k)) (t : Fin k → Finset V)
    (ht : (s : Set (Fin k)).PairwiseDisjoint t) (x : V) :
    degIn G (s.biUnion t) x = ∑ j ∈ s, degIn G (t j) x := by
  simp only [degIn_eq_sum]
  rw [Finset.sum_biUnion ht]

theorem Config.degree_split (c : Config G P) (hP : P.DisjointTerminals) (x : V) :
    G.degree x = degIn G (Finset.univ \ c.Xall) x + ∑ j, degIn G (c.Xb j) x := by
  have h1 : ∑ j, degIn G (c.Xb j) x = degIn G c.Xall x := by
    unfold Config.Xall
    rw [degIn_biUnion]
    intro i _ j _ hij
    exact c.Xb_disjoint hP hij
  rw [h1]
  simp only [degIn_eq_sum]
  rw [Finset.sum_sdiff (Finset.subset_univ _)]
  rw [← G.card_neighborFinset_eq_degree, ← Finset.card_filter]
  congr 1
  ext y; simp

theorem claimDoubleCount (hP : P.DisjointTerminals) : ClaimDoubleCount G P := by
  intro c i0
  rw [Finset.sum_congr rfl (fun x _ => c.degree_split hP x), Finset.sum_add_distrib,
    Finset.sum_comm (s := c.Xb i0) (t := Finset.univ), sum_degIn_comm]

end Basic

/-! ## Slots and modified configurations (§5, swap facts S1–S4) -/

section Slots

variable {G : SimpleGraph V} [DecidableRel G.Adj] {k : ℕ} {P : IndexedPairs (Fin k) V}

/-- The free vertex in slot `(i, b)`: `z_i` (`b = true`) or `z'_i` (`b = false`). -/
def Config.zs (c : Config G P) (i : Fin k) : Bool → V
  | true => c.z i
  | false => c.z' i

@[simp] theorem Config.zs_true (c : Config G P) (i : Fin k) : c.zs i true = c.z i := rfl
@[simp] theorem Config.zs_false (c : Config G P) (i : Fin k) : c.zs i false = c.z' i := rfl

theorem Config.zs_notM (c : Config G P) {i : Fin k} (hi : c.link.IsOpen i) (b : Bool) :
    c.zs i b ∉ terminalFinset P := by
  cases b
  · exact (c.zM i hi).2.1
  · exact (c.zM i hi).1

theorem Config.zs_notmid (c : Config G P) {i : Fin k} (hi : c.link.IsOpen i) (b : Bool)
    (j : Fin k) : c.link.mid j ≠ some (c.zs i b) := by
  cases b
  · exact (c.zmid i hi j).2
  · exact (c.zmid i hi j).1

theorem Config.zs_inj (c : Config G P) {i i' : Fin k} (hi : c.link.IsOpen i)
    (hi' : c.link.IsOpen i') {b b' : Bool} (h : c.zs i b = c.zs i' b') : i = i' ∧ b = b' := by
  by_cases hii : i = i'
  · subst hii
    refine ⟨rfl, ?_⟩
    cases b <;> cases b'
    · rfl
    · exact absurd h.symm (c.zM i hi).2.2
    · exact absurd h (c.zM i hi).2.2
    · rfl
  · exfalso
    have d := c.zdisj i i' hi hi' hii
    have d' := c.zdisj i' i hi' hi (Ne.symm hii)
    cases b <;> cases b'
    · exact d.2.2 h
    · exact d'.2.1 h.symm
    · exact d.2.1 h
    · exact d.1 h

theorem Config.zs_ne_of_ne (c : Config G P) {i i' : Fin k} (hi : c.link.IsOpen i)
    (hi' : c.link.IsOpen i') {b b' : Bool} (h : ¬ (i = i' ∧ b = b')) : c.zs i b ≠ c.zs i' b' :=
  fun e => h (c.zs_inj hi hi' e)

/-- A configuration from a link and a slot function. -/
def Config.ofSlots (L : Link G P) (f : Fin k → Bool → V)
    (hM : ∀ i b, L.IsOpen i → f i b ∉ terminalFinset P)
    (hmid : ∀ i b, L.IsOpen i → ∀ j, L.mid j ≠ some (f i b))
    (hinj : ∀ i b i' b', L.IsOpen i → L.IsOpen i' → f i b = f i' b' → i = i' ∧ b = b') :
    Config G P where
  link := L
  z := fun i => f i true
  z' := fun i => f i false
  zM := fun i hi => ⟨hM i true hi, hM i false hi,
    fun h => Bool.noConfusion (hinj i true i false hi hi h).2⟩
  zmid := fun i hi j => ⟨hmid i true hi j, hmid i false hi j⟩
  zdisj := fun _ _ hi hj hij => ⟨fun h => hij (hinj _ _ _ _ hi hj h).1,
    fun h => hij (hinj _ _ _ _ hi hj h).1, fun h => hij (hinj _ _ _ _ hi hj h).1⟩

theorem Config.ofSlots_zs (L : Link G P) (f : Fin k → Bool → V) hM hmid hinj (i : Fin k)
    (b : Bool) : (Config.ofSlots (G := G) L f hM hmid hinj).zs i b = f i b := by
  cases b <;> rfl

/-- Per-slot contribution to `good`. -/
noncomputable def Config.gs (c : Config G P) (i : Fin k) (b : Bool) : ℕ :=
  if G.Adj (term P i b) (c.zs i b) then 1 else 0

/-- Per-pair contribution to `good`. -/
noncomputable def Config.pv (c : Config G P) (i : Fin k) : ℕ := c.gs i true + c.gs i false

/-- Per-pair contribution to `zz`. -/
noncomputable def Config.zp (c : Config G P) (i : Fin k) : ℕ :=
  if G.Adj (c.z i) (c.z' i) then 1 else 0

theorem Config.good_eq (c : Config G P) : c.good = ∑ i ∈ c.link.opens, c.pv i := rfl

theorem Config.zz_eq (c : Config G P) : c.zz = ∑ i ∈ c.link.opens, c.zp i := rfl

theorem Config.pv_eq (c : Config G P) (i : Fin k) (b : Bool) :
    c.pv i = c.gs i b + c.gs i (!b) := by
  cases b <;> simp [Config.pv, add_comm]

theorem Config.gs_le (c : Config G P) (i : Fin k) (b : Bool) : c.gs i b ≤ 1 := ite_le_one _

theorem Config.zp_eq (c : Config G P) (i : Fin k) (b : Bool) :
    c.zp i = if G.Adj (c.zs i b) (c.zs i (!b)) then 1 else 0 := by
  cases b
  · simp [Config.zp, G.adj_comm]
  · simp [Config.zp]

/-! ### Links -/

theorem Link.isOpen_iff (L : Link G P) (i : Fin k) :
    L.IsOpen i ↔ ¬ G.Adj (P.start i) (P.finish i) ∧ (L.mid i).isSome = false := by
  unfold Link.IsOpen
  rcases L.mid i with _ | y <;> simp

theorem Link.mem_linked (L : Link G P) (i : Fin k) :
    i ∈ L.linked ↔ G.Adj (P.start i) (P.finish i) ∨ (L.mid i).isSome := by
  simp [Link.linked]

/-- Extending a maximum link to an open pair is impossible (S4). -/
theorem Link.Max.not_extend {L : Link G P} (hL : L.Max) (L' : Link G P)
    (hsub : ∀ i, (L.mid i).isSome → (L'.mid i).isSome) {i : Fin k} (hi : L.IsOpen i)
    (hi' : (L'.mid i).isSome) : False := by
  have hss : L.linked ⊂ L'.linked := by
    refine Finset.ssubset_iff_subset_ne.mpr ⟨fun j hj => ?_, fun he => ?_⟩
    · rw [Link.mem_linked] at hj ⊢
      exact hj.imp id (hsub j)
    · have : i ∈ L'.linked := (Link.mem_linked _ _).mpr (Or.inr hi')
      rw [← he, Link.mem_linked] at this
      rcases this with h | h
      · exact hi.1 h
      · rw [hi.2] at h; exact Bool.noConfusion h
  exact absurd (hL L') (not_le.mpr (Finset.card_lt_card hss))

theorem Link.Max.of_isSome_eq {L : Link G P} (hL : L.Max) (L' : Link G P)
    (h : ∀ i, (L'.mid i).isSome = (L.mid i).isSome) :
    L'.Max ∧ (∀ i, L'.IsOpen i ↔ L.IsOpen i) ∧ L'.opens = L.opens := by
  have hlk : L'.linked = L.linked := by
    ext i; simp [Link.mem_linked, h]
  have ho : ∀ i, L'.IsOpen i ↔ L.IsOpen i := fun i => by
    rw [Link.isOpen_iff, Link.isOpen_iff, h]
  refine ⟨fun L'' => hlk ▸ hL L'', ho, ?_⟩
  ext i; simp [Link.mem_opens, ho]

/-- Setting the middle vertex of pair `j` to `v`. -/
def Link.set (L : Link G P) (j : Fin k) (v : V) (hnd : ¬ G.Adj (P.start j) (P.finish j))
    (hv : v ∉ terminalFinset P) (hs : G.Adj (P.start j) v) (ht : G.Adj (P.finish j) v)
    (hfree : ∀ j', j' ≠ j → L.mid j' ≠ some v) : Link G P where
  mid := Function.update L.mid j (some v)
  ok := by
    intro i y hy
    by_cases hij : i = j
    · subst hij
      simp only [Function.update_self, Option.some.injEq] at hy
      subst hy
      exact ⟨hnd, hv, hs, ht⟩
    · rw [Function.update_of_ne hij] at hy
      exact L.ok i y hy
  inj := by
    intro i i' y hi hi'
    by_cases hij : i = j <;> by_cases hij' : i' = j
    · rw [hij, hij']
    · subst hij
      simp only [Function.update_self, Option.some.injEq] at hi
      subst hi
      rw [Function.update_of_ne hij'] at hi'
      exact absurd hi' (hfree i' hij')
    · subst hij'
      simp only [Function.update_self, Option.some.injEq] at hi'
      subst hi'
      rw [Function.update_of_ne hij] at hi
      exact absurd hi (hfree i hij)
    · rw [Function.update_of_ne hij] at hi
      rw [Function.update_of_ne hij'] at hi'
      exact L.inj i i' y hi hi'

theorem Link.set_mid (L : Link G P) (j : Fin k) (v : V) hnd hv hs ht hfree (i : Fin k) :
    (L.set j v hnd hv hs ht hfree).mid i = if i = j then some v else L.mid i := by
  simp only [Link.set, Function.update_apply]

/-- (S4), first form: no free vertex is a common neighbour of an open pair. -/
theorem Link.Max.no_cn {L : Link G P} (hL : L.Max) {i : Fin k} (hi : L.IsOpen i) {v : V}
    (hvM : v ∉ terminalFinset P) (hvmid : ∀ j, L.mid j ≠ some v)
    (hs : G.Adj (P.start i) v) (ht : G.Adj (P.finish i) v) : False :=
  hL.not_extend (L.set i v hi.1 hvM hs ht (fun j _ => hvmid j))
    (fun j hj => by
      rw [Link.set_mid]; split_ifs
      · rfl
      · exact hj)
    hi (by rw [Link.set_mid, if_pos rfl]; rfl)

/-- (S4), second form. -/
theorem Link.Max.no_cn2 {L : Link G P} (hL : L.Max) {i j : Fin k} (hi : L.IsOpen i) {y w : V}
    (hy : L.mid j = some y) (hsy : G.Adj (P.start i) y) (hty : G.Adj (P.finish i) y)
    (hwM : w ∉ terminalFinset P) (hwmid : ∀ j', L.mid j' ≠ some w)
    (hsw : G.Adj (P.start j) w) (htw : G.Adj (P.finish j) w) : False := by
  have hij : i ≠ j := fun e => by subst e; have h2 := hi.2; rw [hy] at h2; simp at h2
  have hwy : w ≠ y := fun e => hwmid j (e ▸ hy)
  have hyM : y ∉ terminalFinset P := (L.ok j y hy).2.1
  let L1 := L.set j w (L.ok j y hy).1 hwM hsw htw (fun j' _ => hwmid j')
  have hfree : ∀ j', j' ≠ i → L1.mid j' ≠ some y := by
    intro j' _
    rw [Link.set_mid]
    split_ifs with h
    · exact fun e => hwy (Option.some.inj e)
    · exact fun e => h (L.inj j' j y e hy)
  let L2 := L1.set i y hi.1 hyM hsy hty hfree
  refine hL.not_extend L2 (fun j' hj' => ?_) hi ?_
  · rw [Link.set_mid, Link.set_mid]
    split_ifs <;> first | rfl | exact hj'
  · rw [Link.set_mid, if_pos rfl]; rfl

/-! ### Membership in `X` -/

theorem Config.start_mem_Xb (c : Config G P) (j : Fin k) : P.start j ∈ c.Xb j := by
  unfold Config.Xb; simp

theorem Config.finish_mem_Xb (c : Config G P) (j : Fin k) : P.finish j ∈ c.Xb j := by
  unfold Config.Xb; simp

theorem Config.mid_mem_Xb (c : Config G P) {j : Fin k} {y : V} (hy : c.link.mid j = some y) :
    y ∈ c.Xb j := by
  unfold Config.Xb; simp [hy]

theorem Config.zs_mem_Xb (c : Config G P) {j : Fin k} (hj : c.link.IsOpen j) (b : Bool) :
    c.zs j b ∈ c.Xb j := by
  unfold Config.Xb; cases b <;> simp [hj]

theorem Config.mem_Xall (c : Config G P) {j : Fin k} {x : V} (h : x ∈ c.Xb j) : x ∈ c.Xall :=
  Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _, h⟩

theorem Config.not_mem_Xall (c : Config G P) {v : V} (hv : v ∉ c.Xall) :
    v ∉ terminalFinset P ∧ (∀ j, c.link.mid j ≠ some v) ∧
      (∀ i b, c.link.IsOpen i → c.zs i b ≠ v) := by
  refine ⟨fun hM => ?_, fun j hj => hv (c.mem_Xall (c.mid_mem_Xb hj)),
    fun i b hi he => hv (c.mem_Xall (he ▸ c.zs_mem_Xb hi b))⟩
  rcases (mem_terminalFinset P v).mp hM with ⟨j, rfl⟩ | ⟨j, rfl⟩
  · exact hv (c.mem_Xall (c.start_mem_Xb j))
  · exact hv (c.mem_Xall (c.finish_mem_Xb j))

end Slots

/-! ## Modified configurations and optimality -/

section Modify

variable {G : SimpleGraph V} [DecidableRel G.Adj] {k : ℕ} {P : IndexedPairs (Fin k) V}

theorem Config.zp_def (c : Config G P) (i : Fin k) :
    c.zp i = if G.Adj (c.zs i true) (c.zs i false) then 1 else 0 := rfl

theorem Config.gs_of_adj (c : Config G P) {i : Fin k} {b : Bool}
    (h : G.Adj (term P i b) (c.zs i b)) : c.gs i b = 1 := by
  simp [Config.gs, h]

theorem Config.gs_of_not (c : Config G P) {i : Fin k} {b : Bool}
    (h : ¬ G.Adj (term P i b) (c.zs i b)) : c.gs i b = 0 := by
  simp [Config.gs, h]

theorem Config.gs_congr {c c' : Config G P} {i : Fin k} {b : Bool}
    (h : c'.zs i b = c.zs i b) : c'.gs i b = c.gs i b := by
  simp [Config.gs, h]

theorem Config.pv_zp_congr {c c' : Config G P} {i : Fin k}
    (h : ∀ β, c'.zs i β = c.zs i β) : c'.pv i = c.pv i ∧ c'.zp i = c.zp i := by
  refine ⟨?_, ?_⟩
  · simp only [Config.pv, Config.gs_congr (h true), Config.gs_congr (h false)]
  · simp only [Config.zp_def, h]

/-- (S1) Replacing the value of slot `(i0, b)` by a vertex `w ∉ X`. -/
def Config.replace (c : Config G P) (i0 : Fin k) (b : Bool) (w : V)
    (hwM : w ∉ terminalFinset P) (hwmid : ∀ j, c.link.mid j ≠ some w)
    (hwfree : ∀ i β, c.link.IsOpen i → c.zs i β ≠ w) : Config G P :=
  Config.ofSlots c.link (fun i β => if i = i0 ∧ β = b then w else c.zs i β)
    (by
      intro i β hi
      try dsimp only
      split_ifs
      · exact hwM
      · exact c.zs_notM hi β)
    (by
      intro i β hi j
      try dsimp only
      split_ifs
      · exact hwmid j
      · exact c.zs_notmid hi β j)
    (by
      intro i β i' β' hi hi' h
      try dsimp only at h
      split_ifs at h with h1 h2 h2
      · exact ⟨h1.1.trans h2.1.symm, h1.2.trans h2.2.symm⟩
      · exact absurd h.symm (hwfree i' β' hi')
      · exact absurd h (hwfree i β hi)
      · exact c.zs_inj hi hi' h)

theorem Config.replace_zs (c : Config G P) (i0 : Fin k) (b : Bool) (w : V) hwM hwmid hwfree
    (i : Fin k) (β : Bool) :
    (c.replace i0 b w hwM hwmid hwfree).zs i β = if i = i0 ∧ β = b then w else c.zs i β :=
  Config.ofSlots_zs _ _ _ _ _ i β

theorem swap_open {k : ℕ} {Op : Fin k → Prop} {p q : Fin k × Bool} (hp : Op p.1) (hq : Op q.1)
    (x : Fin k × Bool) (hx : Op x.1) : Op (Equiv.swap p q x).1 := by
  rw [Equiv.swap_apply_def]
  split_ifs
  · exact hq
  · exact hp
  · exact hx

/-- (S2) Exchanging the values of two slots. -/
def Config.swap (c : Config G P) (p q : Fin k × Bool) (hp : c.link.IsOpen p.1)
    (hq : c.link.IsOpen q.1) : Config G P :=
  Config.ofSlots c.link
    (fun i β => c.zs (Equiv.swap p q (i, β)).1 (Equiv.swap p q (i, β)).2)
    (fun i β hi => c.zs_notM (swap_open hp hq (i, β) hi) _)
    (fun i β hi j => c.zs_notmid (swap_open hp hq (i, β) hi) _ j)
    (by
      intro i β i' β' hi hi' h
      have h2 := c.zs_inj (swap_open hp hq (i, β) hi) (swap_open hp hq (i', β') hi') h
      have h3 : Equiv.swap p q (i, β) = Equiv.swap p q (i', β') := Prod.ext h2.1 h2.2
      have h4 := (Equiv.swap p q).injective h3
      simp only [Prod.mk.injEq] at h4
      exact h4)

theorem Config.swap_zs (c : Config G P) (p q : Fin k × Bool) hp hq (i : Fin k) (β : Bool) :
    (c.swap p q hp hq).zs i β =
      c.zs (Equiv.swap p q (i, β)).1 (Equiv.swap p q (i, β)).2 :=
  Config.ofSlots_zs _ _ _ _ _ i β

/-- The link of (S3): pair `j` gets the middle vertex `z = c.zs i0 b`. -/
def Config.midLink (c : Config G P) {i0 j : Fin k} (hi0 : c.link.IsOpen i0) (b : Bool) {y : V}
    (hy : c.link.mid j = some y) (hs : G.Adj (P.start j) (c.zs i0 b))
    (ht : G.Adj (P.finish j) (c.zs i0 b)) : Link G P :=
  c.link.set j (c.zs i0 b) (c.link.ok j y hy).1 (c.zs_notM hi0 b) hs ht
    (fun j' _ => c.zs_notmid hi0 b j')

theorem Config.midLink_mid (c : Config G P) {i0 j : Fin k} (hi0 : c.link.IsOpen i0) (b : Bool)
    {y : V} (hy : c.link.mid j = some y) hs ht (i : Fin k) :
    (c.midLink hi0 b hy hs ht).mid i = if i = j then some (c.zs i0 b) else c.link.mid i :=
  Link.set_mid _ _ _ _ _ _ _ _ i

theorem Config.midLink_isSome (c : Config G P) {i0 j : Fin k} (hi0 : c.link.IsOpen i0)
    (b : Bool) {y : V} (hy : c.link.mid j = some y) hs ht (i : Fin k) :
    ((c.midLink hi0 b hy hs ht).mid i).isSome = (c.link.mid i).isSome := by
  rw [Config.midLink_mid]
  split_ifs with h
  · subst h; simp [hy]
  · rfl

/-- (S3) Exchanging the free vertex in slot `(i0, b)` with the middle vertex `y` of `j`. -/
def Config.midSwap (c : Config G P) {i0 j : Fin k} (hi0 : c.link.IsOpen i0) (b : Bool) {y : V}
    (hy : c.link.mid j = some y) (hs : G.Adj (P.start j) (c.zs i0 b))
    (ht : G.Adj (P.finish j) (c.zs i0 b)) : Config G P :=
  have hop : ∀ i, (c.midLink hi0 b hy hs ht).IsOpen i → c.link.IsOpen i := fun i h => by
    rw [Link.isOpen_iff] at h ⊢
    rwa [Config.midLink_isSome] at h
  have hwy : c.zs i0 b ≠ y := fun e => c.zs_notmid hi0 b j (e ▸ hy)
  Config.ofSlots (c.midLink hi0 b hy hs ht) (fun i β => if i = i0 ∧ β = b then y else c.zs i β)
    (by
      intro i β hi
      try dsimp only
      split_ifs
      · exact (c.link.ok j y hy).2.1
      · exact c.zs_notM (hop i hi) β)
    (by
      intro i β hi j'
      try dsimp only
      rw [Config.midLink_mid]
      split_ifs with h2 h1 h1
      · exact fun e => hwy (Option.some.inj e)
      · exact fun e => c.zs_ne_of_ne hi0 (hop i hi)
          (fun h => h1 ⟨h.1.symm, h.2.symm⟩) (Option.some.inj e)
      · exact fun e => h2 (c.link.inj j' j y e hy)
      · exact c.zs_notmid (hop i hi) β j')
    (by
      intro i β i' β' hi hi' h
      try dsimp only at h
      split_ifs at h with h1 h2 h2
      · exact ⟨h1.1.trans h2.1.symm, h1.2.trans h2.2.symm⟩
      · exact absurd (h ▸ hy) (c.zs_notmid (hop i' hi') β' j)
      · exact absurd (h.symm ▸ hy) (c.zs_notmid (hop i hi) β j)
      · exact c.zs_inj (hop i hi) (hop i' hi') h)

theorem Config.midSwap_link (c : Config G P) {i0 j : Fin k} (hi0 : c.link.IsOpen i0) (b : Bool)
    {y : V} (hy : c.link.mid j = some y) hs ht :
    (c.midSwap hi0 b hy hs ht).link = c.midLink hi0 b hy hs ht := rfl

theorem Config.midSwap_zs (c : Config G P) {i0 j : Fin k} (hi0 : c.link.IsOpen i0) (b : Bool)
    {y : V} (hy : c.link.mid j = some y) hs ht (i : Fin k) (β : Bool) :
    (c.midSwap hi0 b hy hs ht).zs i β = if i = i0 ∧ β = b then y else c.zs i β := by
  cases β <;> rfl

/-! ### Consequences of optimality -/

theorem Config.Opt.not_better1 {c : Config G P} (hc : c.Opt) (c' : Config G P)
    (hmax : c'.link.Max) (hop : c'.link.opens = c.link.opens) {i0 : Fin k}
    (hi0 : c.link.IsOpen i0)
    (hsame : ∀ i, c.link.IsOpen i → i ≠ i0 → c'.pv i = c.pv i ∧ c'.zp i = c.zp i) :
    c'.pv i0 ≤ c.pv i0 ∧ (c'.pv i0 = c.pv i0 → c'.zp i0 ≤ c.zp i0) := by
  have hmem : i0 ∈ c.link.opens := Link.mem_opens.mpr hi0
  have e1 := sum_change1 (s := c.link.opens) (f := c'.pv) (g := c.pv) hmem
    (fun i hi hne => (hsame i (Link.mem_opens.mp hi) hne).1)
  have e2 := sum_change1 (s := c.link.opens) (f := c'.zp) (g := c.zp) hmem
    (fun i hi hne => (hsame i (Link.mem_opens.mp hi) hne).2)
  have hg := hc.2.1 c' hmax
  rw [Config.good_eq, Config.good_eq, hop] at hg
  refine ⟨by omega, fun heq => ?_⟩
  have hz := hc.2.2 c' hmax (by rw [Config.good_eq, Config.good_eq, hop]; omega)
  rw [Config.zz_eq, Config.zz_eq, hop] at hz
  omega

theorem Config.Opt.not_better2 {c : Config G P} (hc : c.Opt) (c' : Config G P)
    (hmax : c'.link.Max) (hop : c'.link.opens = c.link.opens) {a b : Fin k}
    (ha : c.link.IsOpen a) (hb : c.link.IsOpen b) (hab : a ≠ b)
    (hsame : ∀ i, c.link.IsOpen i → i ≠ a → i ≠ b → c'.pv i = c.pv i) :
    c'.pv a + c'.pv b ≤ c.pv a + c.pv b := by
  have e1 := sum_change2 (s := c.link.opens) (f := c'.pv) (g := c.pv)
    (Link.mem_opens.mpr ha) (Link.mem_opens.mpr hb) hab
    (fun i hi h1 h2 => hsame i (Link.mem_opens.mp hi) h1 h2)
  have hg := hc.2.1 c' hmax
  rw [Config.good_eq, Config.good_eq, hop] at hg
  omega

/-- (S1) used for `good`: a vertex `w ∉ X` adjacent to `term(i0,b)` would improve `good`. -/
theorem Config.Opt.replace_good {c : Config G P} (hc : c.Opt) {i0 : Fin k}
    (hi0 : c.link.IsOpen i0) (b : Bool) {w : V} (hwM : w ∉ terminalFinset P)
    (hwmid : ∀ j, c.link.mid j ≠ some w) (hwfree : ∀ i β, c.link.IsOpen i → c.zs i β ≠ w)
    (hadj : G.Adj (term P i0 b) w) (hnot : ¬ G.Adj (term P i0 b) (c.zs i0 b)) : False := by
  have hz := c.replace_zs i0 b w hwM hwmid hwfree
  have h := (hc.not_better1 (c.replace i0 b w hwM hwmid hwfree) hc.1 rfl hi0
    (fun i _ hi => Config.pv_zp_congr (fun β => by rw [hz]; simp [hi]))).1
  have g1 : (c.replace i0 b w hwM hwmid hwfree).gs i0 b = 1 := by
    apply Config.gs_of_adj; rw [hz, if_pos ⟨rfl, rfl⟩]; exact hadj
  have g2 := Config.gs_congr (c := c) (c' := c.replace i0 b w hwM hwmid hwfree) (i := i0)
    (b := !b) (by rw [hz]; simp)
  have g3 := c.gs_of_not hnot
  rw [Config.pv_eq _ _ b, Config.pv_eq c _ b] at h
  omega

/-- (S1) used for `zz` (Claim 3.5). -/
theorem Config.Opt.replace_zz {c : Config G P} (hc : c.Opt) {i0 : Fin k}
    (hi0 : c.link.IsOpen i0) (b : Bool) {w : V} (hwM : w ∉ terminalFinset P)
    (hwmid : ∀ j, c.link.mid j ≠ some w) (hwfree : ∀ i β, c.link.IsOpen i → c.zs i β ≠ w)
    (hadj : G.Adj (term P i0 b) w) (hw2 : G.Adj w (c.zs i0 (!b)))
    (hzz : ¬ G.Adj (c.z i0) (c.z' i0)) : False := by
  have hz := c.replace_zs i0 b w hwM hwmid hwfree
  have h := hc.not_better1 (c.replace i0 b w hwM hwmid hwfree) hc.1 rfl hi0
    (fun i _ hi => Config.pv_zp_congr (fun β => by rw [hz]; simp [hi]))
  have g1 : (c.replace i0 b w hwM hwmid hwfree).gs i0 b = 1 := by
    apply Config.gs_of_adj; rw [hz, if_pos ⟨rfl, rfl⟩]; exact hadj
  have g2 := Config.gs_congr (c := c) (c' := c.replace i0 b w hwM hwmid hwfree) (i := i0)
    (b := !b) (by rw [hz]; simp)
  have g3 := c.gs_le i0 b
  have z1 : (c.replace i0 b w hwM hwmid hwfree).zp i0 = 1 := by
    rw [Config.zp_eq _ _ b]
    simp [hz, hw2]
  have z2 : c.zp i0 = 0 := by simp [Config.zp, hzz]
  rw [Config.pv_eq _ _ b, Config.pv_eq c _ b] at h
  have := h.2 (by omega)
  omega

/-- (S2) used for `good` (Lemma 3.2, cases (c), (d)). -/
theorem Config.Opt.swap_good {c : Config G P} (hc : c.Opt) {i0 j : Fin k}
    (hi0 : c.link.IsOpen i0) (hj : c.link.IsOpen j) (b b' : Bool)
    (h1 : G.Adj (term P i0 b) (c.zs j b')) (h2 : G.Adj (term P j b') (c.zs i0 b))
    (hnot : ¬ G.Adj (term P i0 b) (c.zs i0 b)) : False := by
  have hpq : (i0, b) ≠ (j, b') := by
    intro e
    simp only [Prod.mk.injEq] at e
    obtain ⟨rfl, rfl⟩ := e
    exact hnot h1
  set c' := c.swap (i0, b) (j, b') hi0 hj with hc'
  have hz := c.swap_zs (i0, b) (j, b') hi0 hj
  have hz1 : c'.zs i0 b = c.zs j b' := by
    rw [hc', hz, Equiv.swap_apply_left]
  have hz2 : c'.zs j b' = c.zs i0 b := by
    rw [hc', hz, Equiv.swap_apply_right]
  have hzo : ∀ i β, (i, β) ≠ (i0, b) → (i, β) ≠ (j, b') → c'.zs i β = c.zs i β := by
    intro i β e1 e2
    rw [hc', hz, Equiv.swap_apply_of_ne_of_ne e1 e2]
  have g1 : c'.gs i0 b = 1 := c'.gs_of_adj (by rw [hz1]; exact h1)
  have g2 : c'.gs j b' = 1 := c'.gs_of_adj (by rw [hz2]; exact h2)
  have g3 := c.gs_of_not hnot
  by_cases hji : j = i0
  · subst hji
    have hb' : b' = !b := by
      cases b <;> cases b' <;> simp_all
    subst hb'
    have h := (hc.not_better1 c' hc.1 rfl hi0 (fun i _ hi => Config.pv_zp_congr
      (fun β => hzo i β (by simp [hi]) (by simp [hi])))).1
    have g4 := c.gs_le j (!b)
    rw [Config.pv_eq _ _ b, Config.pv_eq c _ b] at h
    omega
  · have h := hc.not_better2 c' hc.1 rfl hi0 hj (Ne.symm hji) (fun i _ e1 e2 =>
      (Config.pv_zp_congr (fun β => hzo i β (by simp [e1]) (by simp [e2]))).1)
    have g4 := Config.gs_congr (c := c) (c' := c') (i := i0) (b := !b)
      (hzo i0 (!b) (by simp) (by simp [Ne.symm hji]))
    have g5 := Config.gs_congr (c := c) (c' := c') (i := j) (b := !b')
      (hzo j (!b') (by simp [hji]) (by simp))
    have g6 := c.gs_le j b'
    rw [Config.pv_eq _ i0 b, Config.pv_eq c i0 b, Config.pv_eq _ j b', Config.pv_eq c j b'] at h
    omega

/-- (S3): the exchanged configuration is admissible with the same opens. -/
theorem Config.midSwap_max {c : Config G P} (hc : c.link.Max) {i0 j : Fin k}
    (hi0 : c.link.IsOpen i0) (b : Bool) {y : V} (hy : c.link.mid j = some y) hs ht :
    (c.midSwap hi0 b hy hs ht).link.Max ∧
      (c.midSwap hi0 b hy hs ht).link.opens = c.link.opens := by
  obtain ⟨h1, -, h3⟩ := hc.of_isSome_eq (c.midSwap hi0 b hy hs ht).link
    (c.midLink_isSome hi0 b hy hs ht)
  exact ⟨h1, h3⟩

/-- (S3) used for `good` (Lemma 3.2, case (b)). -/
theorem Config.Opt.mid_good {c : Config G P} (hc : c.Opt) {i0 j : Fin k}
    (hi0 : c.link.IsOpen i0) (b : Bool) {y : V} (hy : c.link.mid j = some y)
    (hs : G.Adj (P.start j) (c.zs i0 b)) (ht : G.Adj (P.finish j) (c.zs i0 b))
    (h1 : G.Adj (term P i0 b) y) (hnot : ¬ G.Adj (term P i0 b) (c.zs i0 b)) : False := by
  have hz := c.midSwap_zs hi0 b hy hs ht
  obtain ⟨hmax, hop⟩ := c.midSwap_max hc.1 hi0 b hy hs ht
  have h := (hc.not_better1 _ hmax hop hi0
    (fun i _ hi => Config.pv_zp_congr (fun β => by rw [hz]; simp [hi]))).1
  have g1 : (c.midSwap hi0 b hy hs ht).gs i0 b = 1 := by
    apply Config.gs_of_adj; rw [hz, if_pos ⟨rfl, rfl⟩]; exact h1
  have g2 := Config.gs_congr (c := c) (c' := c.midSwap hi0 b hy hs ht) (i := i0)
    (b := !b) (by rw [hz]; simp)
  have g3 := c.gs_of_not hnot
  rw [Config.pv_eq _ _ b, Config.pv_eq c _ b] at h
  omega

/-- (S3) used for `zz` (Claim 3.4, Subcases 2.2, 2.3). -/
theorem Config.Opt.mid_zz {c : Config G P} (hc : c.Opt) {i0 j : Fin k}
    (hi0 : c.link.IsOpen i0) (b : Bool) {y : V} (hy : c.link.mid j = some y)
    (hs : G.Adj (P.start j) (c.zs i0 b)) (ht : G.Adj (P.finish j) (c.zs i0 b))
    (h1 : G.Adj (term P i0 b) y) (h2 : G.Adj y (c.zs i0 (!b)))
    (hzz : ¬ G.Adj (c.z i0) (c.z' i0)) : False := by
  have hz := c.midSwap_zs hi0 b hy hs ht
  obtain ⟨hmax, hop⟩ := c.midSwap_max hc.1 hi0 b hy hs ht
  have h := hc.not_better1 _ hmax hop hi0
    (fun i _ hi => Config.pv_zp_congr (fun β => by rw [hz]; simp [hi]))
  have g1 : (c.midSwap hi0 b hy hs ht).gs i0 b = 1 := by
    apply Config.gs_of_adj; rw [hz, if_pos ⟨rfl, rfl⟩]; exact h1
  have g2 := Config.gs_congr (c := c) (c' := c.midSwap hi0 b hy hs ht) (i := i0)
    (b := !b) (by rw [hz]; simp)
  have g3 := c.gs_le i0 b
  have z1 : (c.midSwap hi0 b hy hs ht).zp i0 = 1 := by
    rw [Config.zp_eq _ _ b]
    simp [hz, h2]
  have z2 : c.zp i0 = 0 := by simp [Config.zp, hzz]
  rw [Config.pv_eq _ _ b, Config.pv_eq c _ b] at h
  have := h.2 (by omega)
  omega

end Modify

/-! ## Claims 3.4 and 3.5 (§7) -/

section Claims34

variable {G : SimpleGraph V} [DecidableRel G.Adj] {k : ℕ} {P : IndexedPairs (Fin k) V}

theorem sum4_le {α : Type*} [DecidableEq α] (f : α → ℕ) (a b c d : α) :
    ∑ x ∈ ({a, b, c, d} : Finset α), f x ≤ f a + f b + f c + f d := by
  refine (sum_insert_le' f a _).trans ?_
  have := sum_insert_le' f b {c, d}
  have := sum_pair_le f c d
  omega

theorem sum3_le {α : Type*} [DecidableEq α] (f : α → ℕ) (a b c : α) :
    ∑ x ∈ ({a, b, c} : Finset α), f x ≤ f a + f b + f c := by
  refine (sum_insert_le' f a _).trans ?_
  have := sum_pair_le f b c
  omega

theorem ite_adj_comm (x y : V) :
    (if G.Adj x y then 1 else 0 : ℕ) = if G.Adj y x then 1 else 0 := by
  simp [G.adj_comm]

theorem ite_adj_irrefl (x : V) : (if G.Adj x x then 1 else 0 : ℕ) = 0 := by
  simp

theorem degIn_le4 (a b c d x : V) :
    degIn G {a, b, c, d} x ≤ (if G.Adj x a then 1 else 0) + (if G.Adj x b then 1 else 0) +
      (if G.Adj x c then 1 else 0) + (if G.Adj x d then 1 else 0) := by
  rw [degIn_eq_sum]; exact sum4_le _ _ _ _ _

theorem degIn_le3 (a b c x : V) :
    degIn G {a, b, c} x ≤ (if G.Adj x a then 1 else 0) + (if G.Adj x b then 1 else 0) +
      (if G.Adj x c then 1 else 0) := by
  rw [degIn_eq_sum]; exact sum3_le _ _ _ _

theorem degIn_le2 (a b x : V) :
    degIn G {a, b} x ≤ (if G.Adj x a then 1 else 0) + (if G.Adj x b then 1 else 0) := by
  rw [degIn_eq_sum]; exact sum_pair_le _ _ _

/-- **Claim 3.5** (§7). -/
theorem claim35 : Claim35 G P := by
  intro c hc i0 hi0 hzz v hv
  obtain ⟨hvM, hvmid, hvfree⟩ := c.not_mem_Xall hv
  rw [c.Xb_open hi0]
  refine (degIn_le4 _ _ _ _ _).trans ?_
  have f1 : (if G.Adj v (P.start i0) then 1 else 0) +
      (if G.Adj v (P.finish i0) then 1 else 0) ≤ 1 :=
    ite_add_le_one (fun h => hc.1.no_cn hi0 hvM hvmid h.1.symm h.2.symm)
  have f2 : (if G.Adj v (P.start i0) then 1 else 0) + (if G.Adj v (c.z' i0) then 1 else 0) ≤ 1 :=
    ite_add_le_one (fun h => hc.replace_zz hi0 true hvM hvmid hvfree h.1.symm h.2 hzz)
  have f3 : (if G.Adj v (P.finish i0) then 1 else 0) + (if G.Adj v (c.z i0) then 1 else 0) ≤ 1 :=
    ite_add_le_one (fun h => hc.replace_zz hi0 false hvM hvmid hvfree h.1.symm h.2 hzz)
  have := ite_le_one (G.Adj v (c.z i0))
  have := ite_le_one (G.Adj v (c.z' i0))
  omega

/-- **Claim 3.4-self** (§7): `k(X₀) ≤ 4`. -/
theorem claim34self : Claim34self G P := by
  intro c hc i0 hi0 hzz
  rw [c.Xb_open hi0]
  have hz := hc.1.no_cn hi0 (c.zs_notM hi0 true) (c.zs_notmid hi0 true)
  have hz' := hc.1.no_cn hi0 (c.zs_notM hi0 false) (c.zs_notmid hi0 false)
  have h4 := sum4_le (fun x => degIn G {P.start i0, P.finish i0, c.z i0, c.z' i0} x)
    (P.start i0) (P.finish i0) (c.z i0) (c.z' i0)
  have r1 := degIn_le4 (G := G) (P.start i0) (P.finish i0) (c.z i0) (c.z' i0) (P.start i0)
  have r2 := degIn_le4 (G := G) (P.start i0) (P.finish i0) (c.z i0) (c.z' i0) (P.finish i0)
  have r3 := degIn_le4 (G := G) (P.start i0) (P.finish i0) (c.z i0) (c.z' i0) (c.z i0)
  have r4 := degIn_le4 (G := G) (P.start i0) (P.finish i0) (c.z i0) (c.z' i0) (c.z' i0)
  simp only [ite_adj_irrefl] at r1 r2 r3 r4
  have e1 := ite_of_neg hi0.1
  have e2 := ite_of_neg (p := G.Adj (P.finish i0) (P.start i0)) (fun h => hi0.1 h.symm)
  have e3 := ite_of_neg hzz
  have e4 := ite_of_neg (p := G.Adj (c.z' i0) (c.z i0)) (fun h => hzz h.symm)
  have c1 := ite_adj_comm (G := G) (P.start i0) (c.z i0)
  have c2 := ite_adj_comm (G := G) (P.start i0) (c.z' i0)
  have c3 := ite_adj_comm (G := G) (P.finish i0) (c.z i0)
  have c4 := ite_adj_comm (G := G) (P.finish i0) (c.z' i0)
  have f1 : (if G.Adj (c.z i0) (P.start i0) then 1 else 0) +
      (if G.Adj (c.z i0) (P.finish i0) then 1 else 0) ≤ 1 :=
    ite_add_le_one (fun h => hz h.1.symm h.2.symm)
  have f2 : (if G.Adj (c.z' i0) (P.start i0) then 1 else 0) +
      (if G.Adj (c.z' i0) (P.finish i0) then 1 else 0) ≤ 1 :=
    ite_add_le_one (fun h => hz' h.1.symm h.2.symm)
  omega

/-- **Claim 3.4, Case 1** (§7): `k(X_j) ≤ 12` for open `j ≠ i₀`. -/
theorem claim34open : Claim34open G P := by
  intro c hc i0 hi0 hzz j hj hji
  rw [c.Xb_open hi0, c.Xb_open hj]
  have h4 := sum4_le (fun x => degIn G {P.start j, P.finish j, c.z j, c.z' j} x)
    (P.start i0) (P.finish i0) (c.z i0) (c.z' i0)
  have r1 := degIn_le4 (G := G) (P.start j) (P.finish j) (c.z j) (c.z' j) (P.start i0)
  have r2 := degIn_le4 (G := G) (P.start j) (P.finish j) (c.z j) (c.z' j) (P.finish i0)
  have r3 := degIn_le4 (G := G) (P.start j) (P.finish j) (c.z j) (c.z' j) (c.z i0)
  have r4 := degIn_le4 (G := G) (P.start j) (P.finish j) (c.z j) (c.z' j) (c.z' i0)
  have f1 : (if G.Adj (c.z i0) (P.start j) then 1 else 0) +
      (if G.Adj (c.z i0) (P.finish j) then 1 else 0) ≤ 1 :=
    ite_add_le_one (fun h => hc.1.no_cn hj (c.zs_notM hi0 true) (c.zs_notmid hi0 true)
      h.1.symm h.2.symm)
  have f2 : (if G.Adj (c.z' i0) (P.start j) then 1 else 0) +
      (if G.Adj (c.z' i0) (P.finish j) then 1 else 0) ≤ 1 :=
    ite_add_le_one (fun h => hc.1.no_cn hj (c.zs_notM hi0 false) (c.zs_notmid hi0 false)
      h.1.symm h.2.symm)
  have f3 : (if G.Adj (P.start i0) (c.z j) then 1 else 0) +
      (if G.Adj (P.finish i0) (c.z j) then 1 else 0) ≤ 1 :=
    ite_add_le_one (fun h => hc.1.no_cn hi0 (c.zs_notM hj true) (c.zs_notmid hj true) h.1 h.2)
  have f4 : (if G.Adj (P.start i0) (c.z' j) then 1 else 0) +
      (if G.Adj (P.finish i0) (c.z' j) then 1 else 0) ≤ 1 :=
    ite_add_le_one (fun h => hc.1.no_cn hi0 (c.zs_notM hj false) (c.zs_notmid hj false) h.1 h.2)
  have := ite_le_one (G.Adj (P.start i0) (P.start j))
  have := ite_le_one (G.Adj (P.start i0) (P.finish j))
  have := ite_le_one (G.Adj (P.finish i0) (P.start j))
  have := ite_le_one (G.Adj (P.finish i0) (P.finish j))
  have := ite_le_one (G.Adj (c.z i0) (c.z j))
  have := ite_le_one (G.Adj (c.z i0) (c.z' j))
  have := ite_le_one (G.Adj (c.z' i0) (c.z j))
  have := ite_le_one (G.Adj (c.z' i0) (c.z' j))
  omega

/-- **Claim 3.4, Case 2** (§7): `k(X_j) ≤ 10` for mid `j`. -/
theorem claim34mid : Claim34mid G P := by
  intro c hc i0 hi0 hzz j hj
  obtain ⟨y, hy⟩ := Option.isSome_iff_exists.mp hj
  rw [c.Xb_open hi0, c.Xb_mid hy]
  have h4 := sum4_le (fun x => degIn G {P.start j, P.finish j, y} x)
    (P.start i0) (P.finish i0) (c.z i0) (c.z' i0)
  have r1 := degIn_le3 (G := G) (P.start j) (P.finish j) y (P.start i0)
  have r2 := degIn_le3 (G := G) (P.start j) (P.finish j) y (P.finish i0)
  have r3 := degIn_le3 (G := G) (P.start j) (P.finish j) y (c.z i0)
  have r4 := degIn_le3 (G := G) (P.start j) (P.finish j) y (c.z' i0)
  have := ite_le_one (G.Adj (P.start i0) (P.start j))
  have := ite_le_one (G.Adj (P.start i0) (P.finish j))
  have := ite_le_one (G.Adj (P.finish i0) (P.start j))
  have := ite_le_one (G.Adj (P.finish i0) (P.finish j))
  have := ite_le_one (G.Adj (c.z i0) (P.start j))
  have := ite_le_one (G.Adj (c.z i0) (P.finish j))
  have := ite_le_one (G.Adj (c.z' i0) (P.start j))
  have := ite_le_one (G.Adj (c.z' i0) (P.finish j))
  have := ite_le_one (G.Adj (P.start i0) y)
  have := ite_le_one (G.Adj (P.finish i0) y)
  have := ite_le_one (G.Adj (c.z i0) y)
  have := ite_le_one (G.Adj (c.z' i0) y)
  by_cases hsy : G.Adj (P.start i0) y <;> by_cases hty : G.Adj (P.finish i0) y
  · -- Subcase 2.1
    have f1 : (if G.Adj (c.z i0) (P.start j) then 1 else 0) +
        (if G.Adj (c.z i0) (P.finish j) then 1 else 0) ≤ 1 :=
      ite_add_le_one (fun h => hc.1.no_cn2 hi0 hy hsy hty (c.zs_notM hi0 true)
        (c.zs_notmid hi0 true) h.1.symm h.2.symm)
    have f2 : (if G.Adj (c.z' i0) (P.start j) then 1 else 0) +
        (if G.Adj (c.z' i0) (P.finish j) then 1 else 0) ≤ 1 :=
      ite_add_le_one (fun h => hc.1.no_cn2 hi0 hy hsy hty (c.zs_notM hi0 false)
        (c.zs_notmid hi0 false) h.1.symm h.2.symm)
    omega
  · -- Subcase 2.3: `t y ∉ E`
    have e0 := ite_of_neg hty
    have : ¬ G.Adj (c.z i0) (P.start j) ∨ ¬ G.Adj (c.z i0) (P.finish j) ∨
        ¬ G.Adj (c.z' i0) y := by
      by_contra h
      simp only [not_or, not_not] at h
      exact hc.mid_zz hi0 true hy h.1.symm h.2.1.symm hsy h.2.2.symm hzz
    rcases this with h | h | h <;> have := ite_of_neg h <;> omega
  · -- Subcase 2.2: `s y ∉ E`
    have e0 := ite_of_neg hsy
    have : ¬ G.Adj (c.z' i0) (P.start j) ∨ ¬ G.Adj (c.z' i0) (P.finish j) ∨
        ¬ G.Adj (P.finish i0) y ∨ ¬ G.Adj (c.z i0) y := by
      by_contra h
      simp only [not_or, not_not] at h
      exact hc.mid_zz hi0 false hy h.1.symm h.2.1.symm h.2.2.1 h.2.2.2.symm hzz
    rcases this with h | h | h | h <;> have := ite_of_neg h <;> omega
  · have e0 := ite_of_neg hsy
    have e1 := ite_of_neg hty
    omega

end Claims34

/-! ## Lemma 3.2 (§6) -/

section Lemma32

variable {G : SimpleGraph V} [DecidableRel G.Adj] {k : ℕ} {P : IndexedPairs (Fin k) V}

theorem Config.Xb_open' (c : Config G P) {i : Fin k} (hi : c.link.IsOpen i) (b : Bool) :
    c.Xb i = {term P i b, term P i (!b), c.zs i b, c.zs i (!b)} := by
  rw [c.Xb_open hi]
  cases b <;> (ext x; simp only [Finset.mem_insert, Finset.mem_singleton, TW16.term_true, TW16.term_false,
    Config.zs_true, Config.zs_false, Bool.not_true, Bool.not_false]; try tauto)

theorem not_adj_term_not {i : Fin k} (h : ¬ G.Adj (P.start i) (P.finish i)) (b : Bool) :
    ¬ G.Adj (term P i b) (term P i (!b)) := by
  cases b
  · exact fun h' => h h'.symm
  · exact h

/-- One side of **Lemma 3.2**: `term(i0,b)` is adjacent to `zs(i0,b)`. -/
theorem lemma32_side {δ : ℕ} (S : Setting G P δ) {c : Config G P} (hc : c.Opt) {i0 : Fin k}
    (hi0 : c.link.IsOpen i0) (b : Bool) : G.Adj (term P i0 b) (c.zs i0 b) := by
  by_contra hnot
  have da := c.degree_split S.hP (term P i0 b)
  have dz := c.degree_split S.hP (c.zs i0 b)
  have hout_a : degIn G (Finset.univ \ c.Xall) (term P i0 b) = 0 := by
    unfold degIn
    rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro w hw
    simp only [Finset.mem_inter, SimpleGraph.mem_neighborFinset, Finset.mem_sdiff,
      Finset.mem_univ, true_and] at hw
    obtain ⟨hwM, hwmid, hwfree⟩ := c.not_mem_Xall hw.2
    exact hc.replace_good hi0 b hwM hwmid hwfree hw.1 hnot
  have hout_z : degIn G (Finset.univ \ c.Xall) (c.zs i0 b) ≤
      Fintype.card V - c.Xall.card :=
    (degIn_le_card _ _).trans (by rw [Finset.card_univ_sdiff])
  -- the blocks `j ≠ i0`
  have hblock : ∀ j, j ≠ i0 → degIn G (c.Xb j) (term P i0 b) + degIn G (c.Xb j) (c.zs i0 b) ≤
      (c.Xb j).card + 2 := by
    intro j hji
    rw [c.Xb_card S.hne j]
    by_cases hoj : c.link.IsOpen j
    · have hm : ¬ (c.link.mid j).isSome := by simp [hoj.2]
      rw [if_pos hoj, if_neg hm, if_neg hoj.1, c.Xb_open hoj]
      have r1 := degIn_le4 (G := G) (P.start j) (P.finish j) (c.z j) (c.z' j) (term P i0 b)
      have r2 := degIn_le4 (G := G) (P.start j) (P.finish j) (c.z j) (c.z' j) (c.zs i0 b)
      have f1 : (if G.Adj (term P i0 b) (c.z j) then 1 else 0) +
          (if G.Adj (c.zs i0 b) (P.start j) then 1 else 0) ≤ 1 :=
        ite_add_le_one (fun h => hc.swap_good hi0 hoj b true h.1 h.2.symm hnot)
      have f2 : (if G.Adj (term P i0 b) (c.z' j) then 1 else 0) +
          (if G.Adj (c.zs i0 b) (P.finish j) then 1 else 0) ≤ 1 :=
        ite_add_le_one (fun h => hc.swap_good hi0 hoj b false h.1 h.2.symm hnot)
      have := ite_le_one (G.Adj (term P i0 b) (P.start j))
      have := ite_le_one (G.Adj (term P i0 b) (P.finish j))
      have := ite_le_one (G.Adj (c.zs i0 b) (c.z j))
      have := ite_le_one (G.Adj (c.zs i0 b) (c.z' j))
      omega
    · rcases hmj : c.link.mid j with _ | y
      · have ha : G.Adj (P.start j) (P.finish j) := by
          by_contra ha; exact hoj ⟨ha, hmj⟩
        rw [if_neg hoj, c.Xb_direct ha, if_pos ha]
        have r1 := degIn_le2 (G := G) (P.start j) (P.finish j) (term P i0 b)
        have r2 := degIn_le2 (G := G) (P.start j) (P.finish j) (c.zs i0 b)
        have := ite_le_one (G.Adj (term P i0 b) (P.start j))
        have := ite_le_one (G.Adj (term P i0 b) (P.finish j))
        have := ite_le_one (G.Adj (c.zs i0 b) (P.start j))
        have := ite_le_one (G.Adj (c.zs i0 b) (P.finish j))
        simp only [Option.isSome_none, Bool.false_eq_true, if_false]
        omega
      · have ha := (c.link.ok j y hmj).1
        rw [if_neg hoj, if_neg ha, c.Xb_mid hmj]
        simp only [Option.isSome_some, if_true]
        have r1 := degIn_le3 (G := G) (P.start j) (P.finish j) y (term P i0 b)
        have r2 := degIn_le3 (G := G) (P.start j) (P.finish j) y (c.zs i0 b)
        have := ite_le_one (G.Adj (term P i0 b) (P.start j))
        have := ite_le_one (G.Adj (term P i0 b) (P.finish j))
        have := ite_le_one (G.Adj (c.zs i0 b) (P.start j))
        have := ite_le_one (G.Adj (c.zs i0 b) (P.finish j))
        have := ite_le_one (G.Adj (term P i0 b) y)
        have := ite_le_one (G.Adj (c.zs i0 b) y)
        by_cases hay : G.Adj (term P i0 b) y
        · have f : (if G.Adj (c.zs i0 b) (P.start j) then 1 else 0) +
              (if G.Adj (c.zs i0 b) (P.finish j) then 1 else 0) ≤ 1 :=
            ite_add_le_one (fun h => hc.mid_good hi0 b hmj h.1.symm h.2.symm hay hnot)
          omega
        · have := ite_of_neg hay
          omega
  -- the block `i0`
  have hblock0 : degIn G (c.Xb i0) (term P i0 b) + degIn G (c.Xb i0) (c.zs i0 b) ≤ 2 := by
    rw [c.Xb_open' hi0 b]
    have r1 := degIn_le4 (G := G) (term P i0 b) (term P i0 (!b)) (c.zs i0 b) (c.zs i0 (!b))
      (term P i0 b)
    have r2 := degIn_le4 (G := G) (term P i0 b) (term P i0 (!b)) (c.zs i0 b) (c.zs i0 (!b))
      (c.zs i0 b)
    simp only [ite_adj_irrefl] at r1 r2
    have e1 := ite_of_neg (not_adj_term_not hi0.1 b)
    have e2 := ite_of_neg hnot
    have e3 := ite_of_neg (p := G.Adj (c.zs i0 b) (term P i0 b)) (fun h => hnot h.symm)
    have f : (if G.Adj (term P i0 b) (c.zs i0 (!b)) then 1 else 0) +
        (if G.Adj (c.zs i0 b) (term P i0 (!b)) then 1 else 0) ≤ 1 :=
      ite_add_le_one (fun h => hc.swap_good hi0 hi0 b (!b) h.1 h.2.symm hnot)
    have := ite_le_one (G.Adj (c.zs i0 b) (c.zs i0 (!b)))
    omega
  -- summing up
  let F : Fin k → ℕ := fun j => degIn G (c.Xb j) (term P i0 b) + degIn G (c.Xb j) (c.zs i0 b)
  let B : Fin k → ℕ := fun j => (c.Xb j).card + 2
  have hB : ∑ j, B j = c.Xall.card + 2 * k := by
    simp only [B, Finset.sum_add_distrib, c.Xall_card_eq_sum S.hP, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    ring
  have hcard0 : (c.Xb i0).card = 4 := (claimXcard S.hP S.hne c).2 i0 hi0
  have hFB : ∑ j, F j + 4 ≤ ∑ j, B j := by
    rw [← Finset.add_sum_erase _ F (Finset.mem_univ i0),
      ← Finset.add_sum_erase _ B (Finset.mem_univ i0)]
    have := Finset.sum_le_sum (s := Finset.univ.erase i0) (f := F) (g := B)
      (fun j hj => hblock j (Finset.ne_of_mem_erase hj))
    have h0 : F i0 ≤ 2 := hblock0
    have h0' : B i0 = 6 := by simp only [B, hcard0]
    omega
  have hsplit : ∑ j, F j = ∑ j, degIn G (c.Xb j) (term P i0 b) +
      ∑ j, degIn G (c.Xb j) (c.zs i0 b) := Finset.sum_add_distrib
  have hXle : c.Xall.card ≤ Fintype.card V := Finset.card_le_univ _
  have h1 := S.hdeg (term P i0 b)
  have h2 := S.hdeg (c.zs i0 b)
  have hD := S.two_mul_delta
  omega

/-- **Lemma 3.2** (§6). -/
theorem lemma32 {δ : ℕ} (S : Setting G P δ) : Lemma32 G P := fun _ hc _ hi =>
  ⟨lemma32_side S hc hi true, lemma32_side S hc hi false⟩

end Lemma32

/-! ## Hall deficiency (§3) and Lemma 3.1 (§4) -/

section Hall

variable {G : SimpleGraph V} [DecidableRel G.Adj] {k : ℕ} {P : IndexedPairs (Fin k) V}

theorem Link.linked_add_opens (L : Link G P) : L.linked.card + L.opens.card = k := by
  have h := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin k)))
    (fun i => G.Adj (P.start i) (P.finish i) ∨ (L.mid i).isSome)
  have ho : L.opens = Finset.univ.filter
      (fun i => ¬ (G.Adj (P.start i) (P.finish i) ∨ (L.mid i).isSome)) := by
    ext i; simp [Link.mem_opens, Link.isOpen_iff]
  rw [Link.linked, ho]
  simpa using h

/-- **Hall deficiency** (§3). -/
theorem claimHall : ClaimHall G P := by
  classical
  intro L hL
  by_contra hcon
  have hcon' : ∀ Q : Finset (Fin k), (∀ i ∈ Q, ¬ G.Adj (P.start i) (P.finish i)) →
      Q.card < (Q.biUnion (cn G P)).card + L.opens.card := fun Q hQ => by
    by_contra h; exact hcon ⟨Q, hQ, by omega⟩
  have hu : 1 ≤ L.opens.card := by
    have := hcon' ∅ (by simp); simpa using this
  set d := L.opens.card - 1 with hd
  let ι := {i : Fin k // ¬ G.Adj (P.start i) (P.finish i)}
  let t : ι → Finset (V ⊕ Fin d) := fun i =>
    (cn G P i.1).map Function.Embedding.inl ∪ Finset.univ.map Function.Embedding.inr
  have hall : ∀ s : Finset ι, s.card ≤ (s.biUnion t).card := by
    intro s
    rcases s.eq_empty_or_nonempty with rfl | ⟨i1, hi1⟩
    · simp
    have h := hcon' (s.map (Function.Embedding.subtype _)) (by
      intro i hi; obtain ⟨j, _, rfl⟩ := Finset.mem_map.mp hi; exact j.2)
    rw [Finset.card_map] at h
    have hsub : ((s.map (Function.Embedding.subtype _)).biUnion (cn G P)).map
        Function.Embedding.inl ∪ Finset.univ.map Function.Embedding.inr ⊆ s.biUnion t := by
      intro x hx
      rw [Finset.mem_biUnion]
      rcases Finset.mem_union.mp hx with hx | hx
      · obtain ⟨v, hv, rfl⟩ := Finset.mem_map.mp hx
        obtain ⟨i, hi, hvi⟩ := Finset.mem_biUnion.mp hv
        obtain ⟨j, hj, rfl⟩ := Finset.mem_map.mp hi
        exact ⟨j, hj, Finset.mem_union_left _ (Finset.mem_map_of_mem _ hvi)⟩
      · exact ⟨i1, hi1, Finset.mem_union_right _ hx⟩
    have hc := Finset.card_le_card hsub
    rw [Finset.card_union_of_disjoint, Finset.card_map, Finset.card_map, Finset.card_univ,
      Fintype.card_fin] at hc
    · omega
    · rw [Finset.disjoint_left]
      intro x hx hx'
      obtain ⟨_, _, rfl⟩ := Finset.mem_map.mp hx
      obtain ⟨_, _, h⟩ := Finset.mem_map.mp hx'
      simp at h
  obtain ⟨f, hfinj, hft⟩ := (Finset.all_card_le_biUnion_card_iff_existsInjective' t).mp hall
  have hft' : ∀ i v, f i = Sum.inl v → v ∈ cn G P i.1 := by
    intro i v h
    have := hft i
    rw [h] at this
    simpa [t] using this
  let mid' : Fin k → Option V := fun i =>
    if h : G.Adj (P.start i) (P.finish i) then none else (f ⟨i, h⟩).getLeft?
  have hmid' : ∀ i y, mid' i = some y → ∃ h, f ⟨i, h⟩ = Sum.inl y := by
    intro i y hy
    simp only [mid'] at hy
    split_ifs at hy with h
    refine ⟨h, ?_⟩
    rcases hf : f ⟨i, h⟩ with v | m <;> rw [hf] at hy <;> simp_all
  let L' : Link G P :=
    { mid := mid'
      ok := by
        intro i y hy
        obtain ⟨h, hf⟩ := hmid' i y hy
        have hv := hft' _ _ hf
        simp only [cn, Finset.mem_sdiff, Finset.mem_inter, SimpleGraph.mem_neighborFinset] at hv
        exact ⟨h, hv.2, hv.1.1, hv.1.2⟩
      inj := by
        intro i j y hi hj
        obtain ⟨h1, hf1⟩ := hmid' i y hi
        obtain ⟨h2, hf2⟩ := hmid' j y hj
        exact congrArg Subtype.val (hfinj (hf1.trans hf2.symm)) }
  have hop : L'.opens.card ≤ d := by
    let F : Fin k → V ⊕ Fin d := fun i =>
      if h : G.Adj (P.start i) (P.finish i) then Sum.inl (P.start i) else f ⟨i, h⟩
    have hmaps : Set.MapsTo F (L'.opens : Set (Fin k))
        ((Finset.univ.map Function.Embedding.inr : Finset (V ⊕ Fin d)) : Set (V ⊕ Fin d)) := by
      intro i hi
      have ho := Link.mem_opens.mp hi
      have hnone : mid' i = none := ho.2
      simp only [mid', dif_neg ho.1] at hnone
      simp only [F, dif_neg ho.1]
      rcases hf : f ⟨i, ho.1⟩ with v | m
      · rw [hf] at hnone; simp at hnone
      · simp
    have hinj : Set.InjOn F L'.opens := by
      intro i hi j hj hij
      have hoi := Link.mem_opens.mp hi
      have hoj := Link.mem_opens.mp hj
      simp only [F, dif_neg hoi.1, dif_neg hoj.1] at hij
      exact congrArg Subtype.val (hfinj hij)
    have := Finset.card_le_card_of_injOn F hmaps hinj
    simpa using this
  have h1 := L'.linked_add_opens
  have h2 := L.linked_add_opens
  have h3 := hL L'
  omega

theorem Link.midVerts_card (L : Link G P) : L.midVerts.card = L.mids.card := by
  unfold Link.midVerts
  rw [Finset.card_biUnion]
  · rw [Link.mids, Finset.card_filter]
    refine Finset.sum_congr rfl fun i _ => ?_
    rcases L.mid i with _ | y <;> simp
  · intro i _ j _ hij
    rw [Function.onFun, Finset.disjoint_left]
    intro x hx hx'
    simp only [Option.mem_toFinset, Option.mem_def] at hx hx'
    exact hij (L.inj i j x hx hx')

theorem terminalFinset_eq_biUnion (P : IndexedPairs (Fin k) V) :
    terminalFinset P = Finset.univ.biUnion (fun j => ({P.start j, P.finish j} : Finset V)) := by
  ext v
  simp only [mem_terminalFinset, Finset.mem_biUnion, Finset.mem_univ, true_and,
    Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro (⟨j, rfl⟩ | ⟨j, rfl⟩)
    · exact ⟨j, Or.inl rfl⟩
    · exact ⟨j, Or.inr rfl⟩
  · rintro ⟨j, rfl | rfl⟩
    · exact Or.inl ⟨j, rfl⟩
    · exact Or.inr ⟨j, rfl⟩

theorem pair_disjoint (hP : P.DisjointTerminals) {i j : Fin k} (hij : i ≠ j) :
    Disjoint ({P.start i, P.finish i} : Finset V) {P.start j, P.finish j} := by
  rw [Finset.disjoint_left]
  intro x hx hx'
  have h1 : x ∈ P.terminals i := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> simp [IndexedPairs.terminals]
  have h2 : x ∈ P.terminals j := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx'
    rcases hx' with rfl | rfl <;> simp [IndexedPairs.terminals]
  exact Set.disjoint_left.mp (hP hij) h1 h2

theorem degree_eq_add (A : Finset V) (x : V) :
    G.degree x = degIn G A x + degIn G (Finset.univ \ A) x := by
  simp only [degIn_eq_sum]
  rw [add_comm, Finset.sum_sdiff (Finset.subset_univ _)]
  rw [← G.card_neighborFinset_eq_degree, ← Finset.card_filter]
  congr 1
  ext y; simp

/-- **Lemma 3.1** (§4). -/
theorem lemma31 {δ : ℕ} (S : Setting G P δ) (hH : ClaimHall G P) : Lemma31 G P := by
  classical
  intro L hL
  have hpart := L.card_partition
  have hM : (terminalFinset P).card = 2 * k := terminalFinset_card_eq_two_mul k P S.hP S.hne
  have hmv := L.midVerts_card
  have hdisjMV : Disjoint (terminalFinset P) L.midVerts := by
    rw [Finset.disjoint_left]
    intro v hv hv'
    obtain ⟨j, hj⟩ := Link.mem_midVerts.mp hv'
    exact (L.ok j v hj).2.1 hv
  have hMV := Finset.card_le_univ (terminalFinset P ∪ L.midVerts)
  rw [Finset.card_union_of_disjoint hdisjMV] at hMV
  rcases Nat.eq_zero_or_pos L.opens.card with hu | hu
  · omega
  by_contra hlt
  rw [not_le] at hlt
  have h4k : Fintype.card V < 4 * k := by omega
  have h5 := S.h5 h4k
  obtain ⟨Q, hQnd, hQ⟩ := hH L hL
  set R := Q.biUnion (cn G P) with hR
  have hRM : Disjoint (terminalFinset P) R := by
    rw [Finset.disjoint_left]
    intro v hv hv'
    obtain ⟨j, _, hj⟩ := Finset.mem_biUnion.mp hv'
    simp only [cn, Finset.mem_sdiff] at hj
    exact hj.2 hv
  set Ss := Finset.univ \ (terminalFinset P ∪ R) with hS
  have hMR := Finset.card_le_univ (terminalFinset P ∪ R)
  rw [Finset.card_union_of_disjoint hRM, hM] at hMR
  have hScard : Ss.card = Fintype.card V - (2 * k + R.card) := by
    rw [hS, Finset.card_univ_sdiff, Finset.card_union_of_disjoint hRM, hM]
  have hqk : Q.card ≤ k := by simpa using Finset.card_le_univ Q
  obtain ⟨i, hiQ⟩ : Q.Nonempty := Finset.card_pos.mp (by omega)
  have hSpos : 0 < Ss.card := by have := S.h3k; omega
  obtain ⟨x, hxS⟩ := Finset.card_pos.mp hSpos
  have memS : ∀ v, v ∈ Ss ↔ v ∉ terminalFinset P ∧ v ∉ R := fun v => by
    simp [hS, not_or]
  have hxS' := (memS x).mp hxS
  have hnd := hQnd i hiQ
  have hs := start_mem_terminalFinset P i
  have ht := finish_mem_terminalFinset P i
  have hsS : P.start i ∉ Ss := fun h => ((memS _).mp h).1 hs
  have htS : P.finish i ∉ Ss := fun h => ((memS _).mp h).1 ht
  -- (3.1)
  have hin : degIn G Ss (P.start i) + degIn G Ss (P.finish i) ≤ Ss.card := by
    simp only [degIn_eq_sum, ← Finset.sum_add_distrib]
    have := Finset.sum_le_card_nsmul Ss _ 1 (fun v hv => ite_add_le_one
      (p := G.Adj (P.start i) v) (q := G.Adj (P.finish i) v) (fun h => by
      have hv' := (memS v).mp hv
      apply hv'.2
      exact Finset.mem_biUnion.mpr ⟨i, hiQ, by simp [cn, h.1, h.2, hv'.1]⟩))
    simpa using this
  have hout : ∀ a b : V, a ∉ Ss → b ∉ Ss → a ≠ b → ¬ G.Adj a b →
      degIn G (Finset.univ \ Ss) a + 2 + Ss.card ≤ Fintype.card V := by
    intro a b haS hbS hab hnab
    unfold degIn
    have hsub : G.neighborFinset a ∩ (Finset.univ \ Ss) ⊆
        ((Finset.univ \ Ss).erase a).erase b := by
      intro v hv
      simp only [Finset.mem_inter, SimpleGraph.mem_neighborFinset, Finset.mem_sdiff,
        Finset.mem_univ, true_and] at hv
      simp only [Finset.mem_erase, Finset.mem_sdiff, Finset.mem_univ, true_and]
      exact ⟨fun e => hnab (e ▸ hv.1), fun e => by subst e; exact G.irrefl hv.1, hv.2⟩
    have := Finset.card_le_card hsub
    rw [Finset.card_erase_of_mem (by simp [hbS, Ne.symm hab]),
      Finset.card_erase_of_mem (by simp [haS]), Finset.card_univ_sdiff] at this
    have := Finset.card_le_univ Ss
    omega
  have ho1 := hout _ _ hsS htS (S.hne i) hnd
  have ho2 := hout _ _ htS hsS (S.hne i).symm (fun h => hnd h.symm)
  have d1 := degree_eq_add (G := G) Ss (P.start i)
  have d2 := degree_eq_add (G := G) Ss (P.finish i)
  -- `deg x ≤ n − 1 − q`
  have hxM : degIn G (terminalFinset P) x + Q.card ≤ 2 * k := by
    rw [terminalFinset_eq_biUnion, degIn_biUnion _ _ (fun i _ j _ hij => pair_disjoint S.hP hij)]
    have hb : ∀ j ∈ (Finset.univ : Finset (Fin k)),
        degIn G {P.start j, P.finish j} x + (if j ∈ Q then 1 else 0) ≤ 2 := by
      intro j _
      have r := degIn_le2 (G := G) (P.start j) (P.finish j) x
      have := ite_le_one (G.Adj x (P.start j))
      have := ite_le_one (G.Adj x (P.finish j))
      by_cases hjQ : j ∈ Q
      · have f : (if G.Adj x (P.start j) then 1 else 0) +
            (if G.Adj x (P.finish j) then 1 else 0) ≤ 1 :=
          ite_add_le_one (fun h => hxS'.2 (Finset.mem_biUnion.mpr ⟨j, hjQ, by
            simp [cn, h.1.symm, h.2.symm, hxS'.1]⟩))
        rw [if_pos hjQ]; omega
      · rw [if_neg hjQ]; omega
    have := Finset.sum_le_card_nsmul _ _ 2 hb
    rw [Finset.sum_add_distrib] at this
    simp [Finset.sum_ite_mem] at this
    omega
  have hxout : degIn G (Finset.univ \ terminalFinset P) x + 1 + 2 * k ≤ Fintype.card V := by
    unfold degIn
    have hsub : G.neighborFinset x ∩ (Finset.univ \ terminalFinset P) ⊆
        (Finset.univ \ terminalFinset P).erase x := by
      intro v hv
      simp only [Finset.mem_inter, SimpleGraph.mem_neighborFinset, Finset.mem_sdiff,
        Finset.mem_univ, true_and] at hv
      simp only [Finset.mem_erase, Finset.mem_sdiff, Finset.mem_univ, true_and]
      exact ⟨fun e => by subst e; exact G.irrefl hv.1, hv.2⟩
    have := Finset.card_le_card hsub
    rw [Finset.card_erase_of_mem (by simp [hxS'.1]), Finset.card_univ_sdiff, hM] at this
    have := Finset.card_le_univ (terminalFinset P)
    omega
  have d3 := degree_eq_add (G := G) (terminalFinset P) x
  have e1 := S.hdeg (P.start i)
  have e2 := S.hdeg (P.finish i)
  have e3 := S.hdeg x
  omega

end Hall

/-! ## Assembly (§9) -/

section Assembly

variable {G : SimpleGraph V} [DecidableRel G.Adj] {k : ℕ} {P : IndexedPairs (Fin k) V}

/-- **ClaimConfigExists** (§5) under `Setting`. -/
theorem claimConfigExists {δ : ℕ} (S : Setting G P δ) : ClaimConfigExists G P :=
  claimConfigExists_of_lemma31 (lemma31 S claimHall)

/-- **Lemma 3.3** (§7) under `Setting`. -/
theorem lemma33 {δ : ℕ} (S : Setting G P δ) : Lemma33 G P :=
  lemma33_of_claims S claim34self claim34open claim34mid claim35 (claimXcard S.hP S.hne)
    (claimDoubleCount S.hP)

end Assembly

/-- **Theorem (Kawarabayashi–Kostochka–Yu, upper bound; TW Theorem 4.1).** -/
theorem egawaKKY : EgawaKKY.{u} :=
  egawaKKY_of_fine_claims
    (fun _ _ _ _ _ S => lemma31 S claimHall)
    (fun _ _ _ _ _ S => lemma32 S)
    (fun _ _ _ _ _ _ => claim34self)
    (fun _ _ _ _ _ _ => claim34open)
    (fun _ _ _ _ _ _ => claim34mid)
    (fun _ _ _ _ _ _ => claim35)
    (fun _ _ _ _ _ S => claimXcard S.hP S.hne)
    (fun _ _ _ _ _ S => claimDoubleCount S.hP)


end KKY
end HadwigerConstant
