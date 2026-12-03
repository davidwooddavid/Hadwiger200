import HadwigerConstant.NorinSteiner.Vendor.WoodTweaking.TW16Defs

/-!
# Kawarabayashi–Kostochka–Yu, upper bound: definitions and claim interfaces

Source: K. Kawarabayashi, A. Kostochka, G. Yu, *On sufficient degree conditions for a
graph to be k-linked*, Combin. Probab. Comput. 15 (2006) 685–694, Section 3.
Blueprint: `HadwigerConstant/KKY_blueprint.md` (`§n` below refers to it).

Target: `HadwigerConstant.TW16.EgawaKKY` (TW Theorem 4.1).  We prove the minimum-degree
version directly, and pairs with adjacent terminals are kept as *direct* pairs instead of
KKY's induction step (blueprint §10, K1–K2).

This file contains

* the standing hypotheses `Setting G P δ` (a bad pairing in a graph satisfying the
  hypotheses of `EgawaKKY`);
* partial 2-linkages `Link` (KKY's matching in the auxiliary bipartite graph) and
  configurations `Config` (KKY's assignment `A`), with the lexicographic optimality
  `Config.Opt`;
* the blocks `Xb c j` (KKY's `X_j`) and their union `Xall c` (KKY's `X`);
* every lemma/claim of KKY §3 as a `Prop` (`ClaimHall`, `Lemma31`, `ClaimConfigExists`,
  `Lemma32`, `Claim34self`, `Claim34open`, `Claim34mid`, `Claim35`, `ClaimXcard`,
  `ClaimDoubleCount`, `Lemma33`);
* proofs of the easy parts: Fact D (`Setting.two_mul_delta`), Fact P
  (`Link.card_partition`), existence of a maximum link (`claimMaxExists`), a configuration
  from Lemma 3.1 (`claimConfigExists_of_lemma31`), an optimal configuration
  (`claimOptExists`), Claim 3.4-direct (`claim34direct`), the final linkage
  (`claimFinalLinkage`), the count deriving Lemma 3.3 (`lemma33_of_claims`), and the
  top-level reductions `egawaKKY_of_claims` (from `ClaimConfigExists`, `Lemma32`,
  `Lemma33`) and `egawaKKY_of_fine_claims` (from `Lemma31`, `Lemma32`, `Claim34self`,
  `Claim34open`, `Claim34mid`, `Claim35`, `ClaimXcard`, `ClaimDoubleCount`).

Remaining claim `Prop`s to prove (intended dependencies): `ClaimHall` (Hall's theorem;
no `Setting` field beyond finiteness), `Lemma31` (`Setting`, `ClaimHall`), `Lemma32`
(`Setting`), `Claim34self`, `Claim34open`, `Claim34mid`, `Claim35` (`Setting`: distinct
terminals), `ClaimXcard`, `ClaimDoubleCount` (`Setting`: distinct terminals).

## Conventions

Claims about a fixed graph `G` and pairing `P` are `Prop`s `ClaimXX G P`; they do not
include the standing hypotheses, which are bundled in `Setting G P δ`.  Intended shape:
```
theorem claimXX (S : Setting G P δ) (hYY : ClaimYY G P) ... : ClaimXX G P
```
with dependencies as listed in blueprint §9.
-/

namespace HadwigerConstant
namespace KKY

open HadwigerLean HadwigerLean.Linkedness
open HadwigerConstant.TW16 (EgawaKKY degIn)

set_option linter.unusedSectionVars false

universe u

variable {V : Type u} [Fintype V] [DecidableEq V]

/-! ## Standing hypotheses (§0) -/

/-- The standing hypotheses of KKY §3 in min-degree form (blueprint §0): `P` is a
pairing with `2k` distinct terminals and no linkage in `G`, `δ(G) ≥ δ`, `n ≥ 3k`, and
TW's degree conditions (`2δ ≥ n + 2k − 3` if `n ≥ 4k`; `3δ ≥ n + 5k − 5` if `n < 4k`). -/
structure Setting (G : SimpleGraph V) [DecidableRel G.Adj] {k : ℕ}
    (P : IndexedPairs (Fin k) V) (δ : ℕ) : Prop where
  hP : P.DisjointTerminals
  hne : ∀ i, P.start i ≠ P.finish i
  hnot : ¬ Nonempty (IndexedLinkage G P)
  hdeg : ∀ x, δ ≤ G.degree x
  h3k : 3 * k ≤ Fintype.card V
  h4 : 4 * k ≤ Fintype.card V → Fintype.card V + 2 * k ≤ 2 * δ + 3
  h5 : Fintype.card V < 4 * k → Fintype.card V + 5 * k ≤ 3 * δ + 5

/-- **Fact D** (blueprint §0): under `Setting`, `n + 2k ≤ 2δ + 3` in both ranges. -/
theorem Setting.two_mul_delta {G : SimpleGraph V} [DecidableRel G.Adj] {k : ℕ}
    {P : IndexedPairs (Fin k) V} {δ : ℕ} (S : Setting G P δ) :
    Fintype.card V + 2 * k ≤ 2 * δ + 3 := by
  rcases Nat.lt_or_ge (Fintype.card V) (4 * k) with h | h
  · have := S.h5 h
    omega
  · exact S.h4 h

/-! ## Partial 2-linkages (§2) -/

/-- Common neighbours of pair `i` outside the terminal set (`N_H(M_i)` in KKY). -/
noncomputable def cn (G : SimpleGraph V) [DecidableRel G.Adj] {k : ℕ}
    (P : IndexedPairs (Fin k) V) (i : Fin k) : Finset V :=
  (G.neighborFinset (P.start i) ∩ G.neighborFinset (P.finish i)) \ terminalFinset P

/-- The direct pairs: `s_i t_i ∈ E(G)`. -/
noncomputable def directs (G : SimpleGraph V) [DecidableRel G.Adj] {k : ℕ}
    (P : IndexedPairs (Fin k) V) : Finset (Fin k) :=
  Finset.univ.filter (fun i => G.Adj (P.start i) (P.finish i))

/-- A partial 2-linkage (blueprint §2): an injective partial choice of middle vertices
`y_i ∈ cn(i)` for non-direct pairs (a matching of KKY's bipartite graph `H`). -/
structure Link (G : SimpleGraph V) {k : ℕ} (P : IndexedPairs (Fin k) V) where
  mid : Fin k → Option V
  ok : ∀ i y, mid i = some y → ¬ G.Adj (P.start i) (P.finish i) ∧
    y ∉ terminalFinset P ∧ G.Adj (P.start i) y ∧ G.Adj (P.finish i) y
  inj : ∀ i j y, mid i = some y → mid j = some y → i = j

namespace Link

variable {G : SimpleGraph V} {k : ℕ} {P : IndexedPairs (Fin k) V}

/-- Pair `i` is open: neither direct nor linked through a middle vertex. -/
def IsOpen (L : Link G P) (i : Fin k) : Prop :=
  ¬ G.Adj (P.start i) (P.finish i) ∧ L.mid i = none

instance [DecidableRel G.Adj] (L : Link G P) : DecidablePred L.IsOpen := fun i => by
  unfold IsOpen; infer_instance

variable [DecidableRel G.Adj]

/-- The linked pairs: direct or with a middle vertex. -/
noncomputable def linked (L : Link G P) : Finset (Fin k) :=
  Finset.univ.filter (fun i => G.Adj (P.start i) (P.finish i) ∨ (L.mid i).isSome)

/-- The pairs with a middle vertex (`μ = |mids|`). -/
noncomputable def mids (L : Link G P) : Finset (Fin k) :=
  Finset.univ.filter (fun i => (L.mid i).isSome)

/-- The open pairs (`u = |opens|`). -/
noncomputable def opens (L : Link G P) : Finset (Fin k) :=
  Finset.univ.filter L.IsOpen

/-- The middle vertices. -/
noncomputable def midVerts (L : Link G P) : Finset V :=
  Finset.univ.biUnion (fun i => (L.mid i).toFinset)

/-- A maximum link: no link has more linked pairs. -/
def Max (L : Link G P) : Prop := ∀ L' : Link G P, L'.linked.card ≤ L.linked.card

/-- The empty link. -/
def empty (G : SimpleGraph V) (P : IndexedPairs (Fin k) V) : Link G P where
  mid := fun _ => none
  ok := by simp
  inj := by simp

end Link

/-! ## Configurations (§5) -/

/-- A configuration (KKY's assignment `A`, blueprint §5): a link together with two
distinct free vertices `z_i, z'_i` for each open pair, outside the terminals and the
middle vertices, and distinct across open pairs.  Values at non-open pairs are junk. -/
structure Config (G : SimpleGraph V) {k : ℕ} (P : IndexedPairs (Fin k) V) where
  link : Link G P
  z : Fin k → V
  z' : Fin k → V
  zM : ∀ i, link.IsOpen i → z i ∉ terminalFinset P ∧ z' i ∉ terminalFinset P ∧ z i ≠ z' i
  zmid : ∀ i, link.IsOpen i → ∀ j, link.mid j ≠ some (z i) ∧ link.mid j ≠ some (z' i)
  zdisj : ∀ i j, link.IsOpen i → link.IsOpen j → i ≠ j →
    z i ≠ z j ∧ z i ≠ z' j ∧ z' i ≠ z' j

namespace Config

variable {G : SimpleGraph V} [DecidableRel G.Adj] {k : ℕ} {P : IndexedPairs (Fin k) V}

/-- KKY's number of edges `z_i s_i`, `z'_i t_i` (open pairs only). -/
noncomputable def good (c : Config G P) : ℕ :=
  ∑ i ∈ c.link.opens, ((if G.Adj (P.start i) (c.z i) then 1 else 0) +
    (if G.Adj (P.finish i) (c.z' i) then 1 else 0))

/-- The number of edges `z_i z'_i` (open pairs only). -/
noncomputable def zz (c : Config G P) : ℕ :=
  ∑ i ∈ c.link.opens, (if G.Adj (c.z i) (c.z' i) then 1 else 0)

/-- Lexicographic optimality (blueprint §5): maximum link, then maximum `good`, then
maximum `zz`, over all configurations with a maximum link. -/
def Opt (c : Config G P) : Prop :=
  c.link.Max ∧ (∀ c' : Config G P, c'.link.Max → c'.good ≤ c.good) ∧
    (∀ c' : Config G P, c'.link.Max → c'.good = c.good → c'.zz ≤ c.zz)

/-- The block `X_j` (blueprint §7): `{s_j,t_j,z_j,z'_j}` (open), `{s_j,t_j,y_j}` (mid),
`{s_j,t_j}` (direct). -/
noncomputable def Xb (c : Config G P) (j : Fin k) : Finset V :=
  {P.start j, P.finish j} ∪ (c.link.mid j).toFinset ∪
    (if c.link.IsOpen j then {c.z j, c.z' j} else ∅)

/-- `X = ⋃_j X_j`. -/
noncomputable def Xall (c : Config G P) : Finset V :=
  Finset.univ.biUnion c.Xb

end Config

/-! ## Claim `Prop`s -/

section Claims

variable (G : SimpleGraph V) [DecidableRel G.Adj] {k : ℕ} (P : IndexedPairs (Fin k) V)

open Link Config

/-- Existence of a maximum link (Fact E, proved as `claimMaxExists`). -/
def ClaimMaxExists : Prop := ∃ L : Link G P, L.Max

/-- **Hall deficiency** (§3; KKY's König–Egerváry step): for a maximum link there is a
set `Q` of non-direct pairs with `|⋃_{i∈Q} cn(i)| + u ≤ |Q|`. -/
def ClaimHall : Prop :=
  ∀ L : Link G P, L.Max → ∃ Q : Finset (Fin k),
    (∀ i ∈ Q, ¬ G.Adj (P.start i) (P.finish i)) ∧
      (Q.biUnion (cn G P)).card + L.opens.card ≤ Q.card

/-- **Lemma 3.1** (§4): for a maximum link, `2k + μ + 2u ≤ n`
(needs `Setting.h5` and `ClaimHall`). -/
def Lemma31 : Prop :=
  ∀ L : Link G P, L.Max → 2 * k + L.mids.card + 2 * L.opens.card ≤ Fintype.card V

/-- Some configuration has a maximum link (§5; from `claimMaxExists` and `Lemma31`). -/
def ClaimConfigExists : Prop := ∃ c : Config G P, c.link.Max

/-- An optimal configuration exists (proved from `ClaimConfigExists` as
`claimOptExists`). -/
def ClaimOptExists : Prop := ∃ c : Config G P, c.Opt

/-- **Lemma 3.2** (§6): in an optimal configuration every `z_i` is adjacent to `s_i`
and every `z'_i` to `t_i` (needs Fact D). -/
def Lemma32 : Prop :=
  ∀ c : Config G P, c.Opt → ∀ i, c.link.IsOpen i →
    G.Adj (P.start i) (c.z i) ∧ G.Adj (P.finish i) (c.z' i)

/-- **Claim 3.4-self** (§7, KKY `k₁ = 4`): `Σ_{x ∈ X₀} deg_{X₀}(x) ≤ 4`. -/
def Claim34self : Prop :=
  ∀ c : Config G P, c.Opt → ∀ i0, c.link.IsOpen i0 → ¬ G.Adj (c.z i0) (c.z' i0) →
    ∑ x ∈ c.Xb i0, degIn G (c.Xb i0) x ≤ 4

/-- **Claim 3.4, Case 1** (§7): `k(X_j) ≤ 12` for open `j ≠ i₀`. -/
def Claim34open : Prop :=
  ∀ c : Config G P, c.Opt → ∀ i0, c.link.IsOpen i0 → ¬ G.Adj (c.z i0) (c.z' i0) →
    ∀ j, c.link.IsOpen j → j ≠ i0 → ∑ x ∈ c.Xb i0, degIn G (c.Xb j) x ≤ 12

/-- **Claim 3.4, Case 2** (§7): `k(X_j) ≤ 10` for mid `j`. -/
def Claim34mid : Prop :=
  ∀ c : Config G P, c.Opt → ∀ i0, c.link.IsOpen i0 → ¬ G.Adj (c.z i0) (c.z' i0) →
    ∀ j, (c.link.mid j).isSome → ∑ x ∈ c.Xb i0, degIn G (c.Xb j) x ≤ 10

/-- **Claim 3.4-direct** (§7, new; proved as `claim34direct` given distinct terminals):
`k(X_j) ≤ 8` for direct `j`. -/
def Claim34direct : Prop :=
  ∀ c : Config G P, ∀ i0, c.link.IsOpen i0 →
    ∀ j, G.Adj (P.start j) (P.finish j) → ∑ x ∈ c.Xb i0, degIn G (c.Xb j) x ≤ 8

/-- **Claim 3.5** (§7): every `v ∉ X` has at most two neighbours in `X₀`. -/
def Claim35 : Prop :=
  ∀ c : Config G P, c.Opt → ∀ i0, c.link.IsOpen i0 → ¬ G.Adj (c.z i0) (c.z' i0) →
    ∀ v, v ∉ c.Xall → degIn G (c.Xb i0) v ≤ 2

/-- **Xcard** (§7): `|X| = 4u + 3μ + 2e`, and `|X₀| = 4` for open `i₀`
(pure counting; needs distinct terminals). -/
def ClaimXcard : Prop :=
  ∀ c : Config G P,
    c.Xall.card = 4 * c.link.opens.card + 3 * c.link.mids.card + 2 * (directs G P).card ∧
    ∀ i0, c.link.IsOpen i0 → (c.Xb i0).card = 4

/-- **Double counting** (§7): `Σ_{x∈X₀} deg x = Σ_{v ∉ X} deg_{X₀}(v) + Σ_j k(X_j)`
(pure counting; needs the blocks pairwise disjoint, i.e. distinct terminals). -/
def ClaimDoubleCount : Prop :=
  ∀ c : Config G P, ∀ i0,
    ∑ x ∈ c.Xb i0, G.degree x =
      ∑ v ∈ Finset.univ \ c.Xall, degIn G (c.Xb i0) v +
        ∑ j, ∑ x ∈ c.Xb i0, degIn G (c.Xb j) x

/-- **Lemma 3.3** (§7): in an optimal configuration every `z_i` is adjacent to `z'_i`. -/
def Lemma33 : Prop :=
  ∀ c : Config G P, c.Opt → ∀ i, c.link.IsOpen i → G.Adj (c.z i) (c.z' i)

end Claims

/-! ## Proved parts -/

section Proved

variable {G : SimpleGraph V} [DecidableRel G.Adj] {k : ℕ} {P : IndexedPairs (Fin k) V}

/-- **Fact P**: open, mid and direct pairs partition `[k]`. -/
theorem Link.card_partition (L : Link G P) :
    L.opens.card + L.mids.card + (directs G P).card = k := by
  have h : ∀ i, ((if L.IsOpen i then 1 else 0) + (if (L.mid i).isSome then 1 else 0) +
      (if G.Adj (P.start i) (P.finish i) then 1 else 0) : ℕ) = 1 := by
    intro i
    by_cases hm : L.mid i = none
    · have h2 : ¬ (L.mid i).isSome := by simp [hm]
      by_cases ha : G.Adj (P.start i) (P.finish i)
      · have h1 : ¬ L.IsOpen i := fun h => h.1 ha
        rw [if_neg h1, if_neg h2, if_pos ha]
      · have h1 : L.IsOpen i := ⟨ha, hm⟩
        rw [if_pos h1, if_neg h2, if_neg ha]
    · obtain ⟨y, hy⟩ := Option.ne_none_iff_exists'.mp hm
      have ha := (L.ok i y hy).1
      have h1 : ¬ L.IsOpen i := fun h => hm h.2
      have h2 : (L.mid i).isSome := by simp [hy]
      rw [if_neg h1, if_pos h2, if_neg ha]
  simp only [Link.opens, Link.mids, directs, Finset.card_filter]
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  simp [h]

theorem Link.linked_card_le (L : Link G P) : L.linked.card ≤ k := by
  unfold Link.linked
  exact (Finset.card_filter_le _ _).trans (by simp)

/-- **Fact E**: a maximum link exists. -/
theorem claimMaxExists : ClaimMaxExists G P := by
  classical
  let N := Nat.findGreatest (fun n => ∃ L : Link G P, L.linked.card = n) k
  have hN : ∃ L : Link G P, L.linked.card = N :=
    Nat.findGreatest_spec (P := fun n => ∃ L : Link G P, L.linked.card = n)
      (m := (Link.empty G P).linked.card) (Link.linked_card_le _) ⟨_, rfl⟩
  obtain ⟨L, hL⟩ := hN
  exact ⟨L, fun L' => hL ▸ Nat.le_findGreatest (Link.linked_card_le L') ⟨L', rfl⟩⟩

theorem Link.opens_card_le (L : Link G P) : L.opens.card ≤ k := by
  unfold Link.opens
  exact (Finset.card_filter_le _ _).trans (by simp)

theorem Config.good_le (c : Config G P) : c.good ≤ 2 * k := by
  unfold Config.good
  have h := Finset.sum_le_card_nsmul c.link.opens
    (fun i => ((if G.Adj (P.start i) (c.z i) then 1 else 0) +
      (if G.Adj (P.finish i) (c.z' i) then 1 else 0) : ℕ)) 2
    (fun i _ => by split_ifs <;> simp)
  have := c.link.opens_card_le
  simp only [smul_eq_mul] at h
  omega

theorem Config.zz_le (c : Config G P) : c.zz ≤ k := by
  unfold Config.zz
  have h := Finset.sum_le_card_nsmul c.link.opens
    (fun i => (if G.Adj (c.z i) (c.z' i) then 1 else 0 : ℕ)) 1
    (fun i _ => by split_ifs <;> simp)
  have := c.link.opens_card_le
  simp only [smul_eq_mul] at h
  omega

/-- An optimal configuration exists once some configuration has a maximum link. -/
theorem claimOptExists (h : ClaimConfigExists G P) : ClaimOptExists G P := by
  classical
  obtain ⟨c0, hc0⟩ := h
  let A := fun g => ∃ c : Config G P, c.link.Max ∧ c.good = g
  let Gm := Nat.findGreatest A (2 * k)
  obtain ⟨c1, hc1, hg1⟩ : A Gm :=
    Nat.findGreatest_spec (P := A) (m := c0.good) c0.good_le ⟨c0, hc0, rfl⟩
  have hGm : ∀ c : Config G P, c.link.Max → c.good ≤ Gm := fun c hc =>
    Nat.le_findGreatest c.good_le ⟨c, hc, rfl⟩
  let B := fun z => ∃ c : Config G P, c.link.Max ∧ c.good = Gm ∧ c.zz = z
  let Zm := Nat.findGreatest B k
  obtain ⟨c2, hc2, hg2, hz2⟩ : B Zm :=
    Nat.findGreatest_spec (P := B) (m := c1.zz) c1.zz_le ⟨c1, hc1, hg1, rfl⟩
  refine ⟨c2, hc2, fun c' hc' => hg2 ▸ hGm c' hc', fun c' hc' hg' => ?_⟩
  rw [hz2]
  exact Nat.le_findGreatest c'.zz_le ⟨c', hc', hg'.trans hg2, rfl⟩

theorem Config.Xb_card_le_four (c : Config G P) {i : Fin k} (hi : c.link.IsOpen i) :
    (c.Xb i).card ≤ 4 := by
  unfold Config.Xb
  rw [if_pos hi, hi.2]
  refine (Finset.card_union_le _ _).trans ?_
  refine (Nat.add_le_add_right (Finset.card_union_le _ _) _).trans ?_
  have h1 : ({P.start i, P.finish i} : Finset V).card ≤ 2 := Finset.card_le_two
  have h2 : ({c.z i, c.z' i} : Finset V).card ≤ 2 := Finset.card_le_two
  simp only [Option.toFinset_none, Finset.card_empty]
  omega

/-- **Claim 3.4-direct**: `k(X_j) ≤ 8` for direct `j`. -/
theorem claim34direct : Claim34direct G P := by
  intro c i0 hi0 j hj
  have hmid : c.link.mid j = none := by
    rcases hm : c.link.mid j with _ | y
    · rfl
    · exact absurd hj (c.link.ok j y hm).1
  have hnopen : ¬ c.link.IsOpen j := fun h => h.1 hj
  have hXj : (c.Xb j).card ≤ 2 := by
    unfold Config.Xb
    rw [if_neg hnopen, hmid]
    simpa using (Finset.card_le_two : ({P.start j, P.finish j} : Finset V).card ≤ 2)
  have h := Finset.sum_le_card_nsmul (c.Xb i0) (fun x => degIn G (c.Xb j) x) 2
    (fun x _ => (Finset.card_le_card Finset.inter_subset_right).trans hXj)
  have := c.Xb_card_le_four hi0
  simp only [smul_eq_mul] at h
  omega



/-! ### Configurations from Lemma 3.1 (§5) -/

theorem Link.midVerts_card_le (L : Link G P) : L.midVerts.card ≤ L.mids.card := by
  unfold Link.midVerts Link.mids
  refine Finset.card_biUnion_le.trans (le_of_eq ?_)
  rw [Finset.card_filter]
  refine Finset.sum_congr rfl fun i _ => ?_
  rcases L.mid i with _ | y <;> simp

theorem Link.mem_midVerts {L : Link G P} {v : V} : v ∈ L.midVerts ↔ ∃ j, L.mid j = some v := by
  simp [Link.midVerts, Option.mem_toFinset]

theorem Link.mem_opens {L : Link G P} {i : Fin k} : i ∈ L.opens ↔ L.IsOpen i := by
  simp [Link.opens]

/-- **ClaimConfigExists** from Lemma 3.1 (§5): the free vertices
`Z = V − M − midVerts(L)` of a maximum link `L` number at least `2u`. -/
theorem claimConfigExists_of_lemma31 (h31 : Lemma31 G P) : ClaimConfigExists G P := by
  classical
  obtain ⟨L, hL⟩ := claimMaxExists (G := G) (P := P)
  have h := h31 L hL
  set Zs : Finset V := Finset.univ \ (terminalFinset P ∪ L.midVerts) with hZs
  have hM : (terminalFinset P).card ≤ 2 * k := by
    simpa using terminalFinset_card_le P
  have hZcard : 2 * L.opens.card ≤ Zs.card := by
    rw [hZs, Finset.card_univ_sdiff]
    have := Finset.card_union_le (terminalFinset P) L.midVerts
    have := L.midVerts_card_le
    omega
  have hcard : Fintype.card ({i // i ∈ L.opens} × Bool) ≤ Fintype.card {v // v ∈ Zs} := by
    simpa [Fintype.card_prod, mul_comm] using hZcard
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hcard
  let zf : Bool → Fin k → V := fun b i =>
    if h : i ∈ L.opens then (e (⟨i, h⟩, b)).1 else P.start i
  have hzf : ∀ b i (h : i ∈ L.opens), zf b i = (e (⟨i, h⟩, b)).1 := fun b i h => by
    simp [zf, h]
  have hZ : ∀ b i (h : i ∈ L.opens), zf b i ∉ terminalFinset P ∧ zf b i ∉ L.midVerts := by
    intro b i h
    have := (e (⟨i, h⟩, b)).2
    rw [hzf b i h]
    simp only [hZs, Finset.mem_sdiff, Finset.mem_univ, Finset.mem_union, true_and] at this
    exact not_or.mp this
  have hinj : ∀ b b' i i' (h : i ∈ L.opens) (h' : i' ∈ L.opens), zf b i = zf b' i' →
      i = i' ∧ b = b' := by
    intro b b' i i' h h' heq
    rw [hzf b i h, hzf b' i' h'] at heq
    have := e.injective (Subtype.ext heq)
    simp only [Prod.mk.injEq, Subtype.mk.injEq] at this
    exact this
  refine ⟨⟨L, zf true, zf false, ?_, ?_, ?_⟩, hL⟩
  · intro i hi
    have h := Link.mem_opens.mpr hi
    refine ⟨(hZ true i h).1, (hZ false i h).1, fun heq => ?_⟩
    exact Bool.noConfusion (hinj true false i i h h heq).2
  · intro i hi j
    have h := Link.mem_opens.mpr hi
    exact ⟨fun hj => (hZ true i h).2 (Link.mem_midVerts.mpr ⟨j, hj⟩),
      fun hj => (hZ false i h).2 (Link.mem_midVerts.mpr ⟨j, hj⟩)⟩
  · intro i j hi hj hij
    have h := Link.mem_opens.mpr hi
    have h' := Link.mem_opens.mpr hj
    exact ⟨fun heq => hij (hinj _ _ i j h h' heq).1, fun heq => hij (hinj _ _ i j h h' heq).1,
      fun heq => hij (hinj _ _ i j h h' heq).1⟩

/-! ### The final linkage (§8) -/

/-- The vertex list of the path of pair `i` in the final linkage (§8):
`s_i t_i` (direct), `s_i y_i t_i` (mid), `s_i z_i z'_i t_i` (open). -/
def Config.pathList (c : Config G P) (i : Fin k) : List V :=
  if G.Adj (P.start i) (P.finish i) then [P.start i, P.finish i]
  else (c.link.mid i).elim [P.start i, c.z i, c.z' i, P.finish i]
    (fun y => [P.start i, y, P.finish i])

theorem start_mem_terminalFinset (P : IndexedPairs (Fin k) V) (i : Fin k) :
    P.start i ∈ terminalFinset P := (mem_terminalFinset P _).mpr (Or.inl ⟨i, rfl⟩)

theorem finish_mem_terminalFinset (P : IndexedPairs (Fin k) V) (i : Fin k) :
    P.finish i ∈ terminalFinset P := (mem_terminalFinset P _).mpr (Or.inr ⟨i, rfl⟩)

theorem Config.mem_pathList (c : Config G P) {i : Fin k} {x : V} (hx : x ∈ c.pathList i) :
    (x = P.start i ∨ x = P.finish i) ∨
      (x ∉ terminalFinset P ∧ (c.link.mid i = some x ∨
        (c.link.IsOpen i ∧ (x = c.z i ∨ x = c.z' i)))) := by
  unfold Config.pathList at hx
  by_cases ha : G.Adj (P.start i) (P.finish i)
  · rw [if_pos ha] at hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    exact Or.inl hx
  · rw [if_neg ha] at hx
    rcases hm : c.link.mid i with _ | y
    · rw [hm] at hx
      have ho : c.link.IsOpen i := ⟨ha, hm⟩
      obtain ⟨hz, hz', -⟩ := c.zM i ho
      simp only [Option.elim, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact Or.inl (Or.inl rfl)
      · exact Or.inr ⟨hz, Or.inr ⟨ho, Or.inl rfl⟩⟩
      · exact Or.inr ⟨hz', Or.inr ⟨ho, Or.inr rfl⟩⟩
      · exact Or.inl (Or.inr rfl)
    · rw [hm] at hx
      simp only [Option.elim, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact Or.inl (Or.inl rfl)
      · exact Or.inr ⟨(c.link.ok i _ hm).2.1, Or.inl rfl⟩
      · exact Or.inl (Or.inr rfl)

theorem Config.pathList_ne_nil (c : Config G P) (i : Fin k) : c.pathList i ≠ [] := by
  unfold Config.pathList
  split_ifs
  · simp
  · rcases c.link.mid i with _ | y <;> simp [Option.elim]

theorem Config.pathList_ok (c : Config G P) (hne : ∀ i, P.start i ≠ P.finish i)
    (h : ∀ i, c.link.IsOpen i → G.Adj (P.start i) (c.z i) ∧ G.Adj (c.z i) (c.z' i) ∧
      G.Adj (c.z' i) (P.finish i)) (i : Fin k) :
    TW16.PathOK G P i (c.pathList i) := by
  have hs := start_mem_terminalFinset P i
  have ht := finish_mem_terminalFinset P i
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold Config.pathList
    by_cases ha : G.Adj (P.start i) (P.finish i)
    · rw [if_pos ha]; simpa using ha
    · rw [if_neg ha]
      rcases hm : c.link.mid i with _ | y
      · obtain ⟨h1, h2, h3⟩ := h i ⟨ha, hm⟩
        simp [Option.elim, h1, h2, h3]
      · obtain ⟨-, -, h1, h2⟩ := c.link.ok i y hm
        simp [Option.elim, h1, h2.symm]
  · unfold Config.pathList
    by_cases ha : G.Adj (P.start i) (P.finish i)
    · rw [if_pos ha]; simpa using hne i
    · rw [if_neg ha]
      rcases hm : c.link.mid i with _ | y
      · obtain ⟨hz, hz', hzz⟩ := c.zM i ⟨ha, hm⟩
        have e1 : P.start i ≠ c.z i := fun e => hz (e ▸ hs)
        have e2 : P.start i ≠ c.z' i := fun e => hz' (e ▸ hs)
        have e3 : c.z i ≠ P.finish i := fun e => hz (e ▸ ht)
        have e4 : c.z' i ≠ P.finish i := fun e => hz' (e ▸ ht)
        simp [Option.elim, e1, e2, e3, e4, hzz, hne i]
      · obtain ⟨-, hy, -, -⟩ := c.link.ok i y hm
        have e1 : P.start i ≠ y := fun e => hy (e ▸ hs)
        have e3 : y ≠ P.finish i := fun e => hy (e ▸ ht)
        simp [Option.elim, e1, e3, hne i]
  · intro _
    unfold Config.pathList
    split_ifs
    · simp
    · rcases c.link.mid i with _ | y <;> simp [Option.elim]
  · intro _
    unfold Config.pathList
    split_ifs
    · simp
    · rcases c.link.mid i with _ | y <;> simp [Option.elim]
  · unfold Config.pathList
    split_ifs
    · simp
    · rcases c.link.mid i with _ | y <;> simp [Option.elim]
  · intro x hx hxM
    rcases c.mem_pathList hx with h1 | ⟨h2, -⟩
    · exact h1
    · exact absurd hxM h2

theorem Config.pathList_disj (c : Config G P) (hP : P.DisjointTerminals) {i j : Fin k}
    (hij : i ≠ j) {x : V} (hi : x ∈ c.pathList i) (hj : x ∈ c.pathList j) : False := by
  rcases c.mem_pathList hi with hti | ⟨hMi, hi'⟩ <;>
    rcases c.mem_pathList hj with htj | ⟨hMj, hj'⟩
  · have h1 : x ∈ P.terminals i := by
      rcases hti with rfl | rfl <;> simp [IndexedPairs.terminals]
    have h2 : x ∈ P.terminals j := by
      rcases htj with rfl | rfl <;> simp [IndexedPairs.terminals]
    exact Set.disjoint_left.mp (hP hij) h1 h2
  · rcases hti with rfl | rfl
    · exact hMj (start_mem_terminalFinset P i)
    · exact hMj (finish_mem_terminalFinset P i)
  · rcases htj with rfl | rfl
    · exact hMi (start_mem_terminalFinset P j)
    · exact hMi (finish_mem_terminalFinset P j)
  · rcases hi' with hmi | ⟨hoi, hzi⟩ <;> rcases hj' with hmj | ⟨hoj, hzj⟩
    · exact hij (c.link.inj i j x hmi hmj)
    · rcases hzj with rfl | rfl
      · exact (c.zmid j hoj i).1 hmi
      · exact (c.zmid j hoj i).2 hmi
    · rcases hzi with rfl | rfl
      · exact (c.zmid i hoi j).1 hmj
      · exact (c.zmid i hoi j).2 hmj
    · obtain ⟨d1, d2, d3⟩ := c.zdisj i j hoi hoj hij
      obtain ⟨-, d5, -⟩ := c.zdisj j i hoj hoi (Ne.symm hij)
      rcases hzi with rfl | rfl <;> rcases hzj with h | h
      · exact d1 h
      · exact d2 h
      · exact d5 h.symm
      · exact d3 h

/-- **Final linkage** (§8): a configuration whose open pairs all have the path
`s_i z_i z'_i t_i` yields a linkage of `P`. -/
theorem claimFinalLinkage (hP : P.DisjointTerminals) (hne : ∀ i, P.start i ≠ P.finish i)
    (c : Config G P)
    (h : ∀ i, c.link.IsOpen i → G.Adj (P.start i) (c.z i) ∧ G.Adj (c.z i) (c.z' i) ∧
      G.Adj (c.z' i) (P.finish i)) :
    Nonempty (IndexedLinkage G P) := by
  by_contra hnot
  let L : TW16.PL G P :=
    { seq := c.pathList
      ok := c.pathList_ok hne h
      disj := fun i j hij x hi hj => c.pathList_disj hP hij hi hj }
  obtain ⟨i, hi⟩ := TW16.claimA2 hnot L
  exact c.pathList_ne_nil i hi

/-! ### Lemma 3.3 from the claims (§7) and the top-level reduction (§9) -/

/-- **Lemma 3.3** from Claims 3.4, 3.5 and the counting facts (§7). -/
theorem lemma33_of_claims {δ : ℕ} (S : Setting G P δ) (h34s : Claim34self G P)
    (h34o : Claim34open G P) (h34m : Claim34mid G P) (h35 : Claim35 G P)
    (hX : ClaimXcard G P) (hD : ClaimDoubleCount G P) : Lemma33 G P := by
  classical
  intro c hc i0 hi0
  by_contra hzz
  obtain ⟨hXall, hX0card⟩ := hX c
  have hcard0 := hX0card i0 hi0
  -- F ≥ 4δ
  have hF : 4 * δ ≤ ∑ x ∈ (c.Xb i0), G.degree x := by
    have := Finset.card_nsmul_le_sum (c.Xb i0) (fun x => G.degree x) δ (fun x _ => S.hdeg x)
    simpa [hcard0, smul_eq_mul] using this
  -- outside part
  have hA : ∑ v ∈ Finset.univ \ c.Xall, degIn G (c.Xb i0) v ≤ 2 * (Fintype.card V - c.Xall.card) := by
    have := Finset.sum_le_card_nsmul (Finset.univ \ c.Xall) (fun v => degIn G (c.Xb i0) v) 2
      (fun v hv => h35 c hc i0 hi0 hzz v (Finset.mem_sdiff.mp hv).2)
    rw [Finset.card_univ_sdiff] at this
    simpa [smul_eq_mul, mul_comm] using this
  -- block part
  let h : Fin k → ℕ := fun j => (if c.link.IsOpen j then 12 else 0) +
    (if (c.link.mid j).isSome then 10 else 0) +
    (if G.Adj (P.start j) (P.finish j) then 8 else 0)
  have hsumh : ∑ j, h j = 12 * c.link.opens.card + 10 * c.link.mids.card +
      8 * (directs G P).card := by
    simp only [h, Finset.sum_add_distrib, Link.opens, Link.mids, directs]
    simp only [← Finset.sum_filter, Finset.sum_const, smul_eq_mul]
    ring
  have hhi0 : h i0 = 12 := by
    have h2 : ¬ (c.link.mid i0).isSome := by simp [hi0.2]
    simp only [h, if_pos hi0, if_neg h2, if_neg hi0.1]
  have hle : ∀ j ∈ Finset.univ.erase i0, ∑ x ∈ (c.Xb i0), degIn G (c.Xb j) x ≤ h j := by
    intro j hj
    have hji : j ≠ i0 := Finset.ne_of_mem_erase hj
    by_cases ho : c.link.IsOpen j
    · have := h34o c hc i0 hi0 hzz j ho hji
      simp only [h, if_pos ho]
      omega
    · by_cases hm : (c.link.mid j).isSome
      · have := h34m c hc i0 hi0 hzz j hm
        simp only [h, if_pos hm]
        omega
      · have hmn : c.link.mid j = none := by simpa using hm
        have ha : G.Adj (P.start j) (P.finish j) := by
          by_contra ha
          exact ho ⟨ha, hmn⟩
        have := claim34direct c i0 hi0 j ha
        simp only [h, if_pos ha]
        omega
  have hB : ∑ j, ∑ x ∈ (c.Xb i0), degIn G (c.Xb j) x ≤ 4 + (∑ j, h j - 12) := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i0),
      ← Finset.add_sum_erase _ h (Finset.mem_univ i0), hhi0]
    have := Finset.sum_le_sum hle
    have := h34s c hc i0 hi0 hzz
    omega
  have hDc := hD c i0
  have hpart := c.link.card_partition
  have hu : 1 ≤ c.link.opens.card :=
    Finset.card_pos.mpr ⟨i0, by simp [Link.opens, hi0]⟩
  have hXle : c.Xall.card ≤ Fintype.card V := Finset.card_le_univ _
  have hDelta := S.two_mul_delta
  rw [hsumh] at hB
  omega

/-- **Top-level reduction** (§9): `EgawaKKY` follows from `ClaimConfigExists`,
`Lemma32` and `Lemma33` (each under `Setting`). -/
theorem egawaKKY_of_claims
    (hConf : ∀ {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
      [DecidableRel G.Adj] {k : ℕ} (P : IndexedPairs (Fin k) V) (δ : ℕ),
      Setting G P δ → ClaimConfigExists G P)
    (h32 : ∀ {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
      [DecidableRel G.Adj] {k : ℕ} (P : IndexedPairs (Fin k) V) (δ : ℕ),
      Setting G P δ → Lemma32 G P)
    (h33 : ∀ {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
      [DecidableRel G.Adj] {k : ℕ} (P : IndexedPairs (Fin k) V) (δ : ℕ),
      Setting G P δ → Lemma33 G P) :
    EgawaKKY.{u} := by
  intro W _ _ H _ k δ _hk h3k hdeg h4 h5 P hP hne
  by_contra hnot
  have S : Setting H P δ := ⟨hP, hne, hnot, hdeg, h3k, h4, h5⟩
  obtain ⟨c, hc⟩ := claimOptExists (hConf H P δ S)
  apply hnot
  refine claimFinalLinkage hP hne c fun i hi => ?_
  obtain ⟨h1, h2⟩ := h32 H P δ S c hc i hi
  exact ⟨h1, h33 H P δ S c hc i hi, h2.symm⟩

/-- **Top-level reduction, fine-grained** (§9): `EgawaKKY` from Lemma 3.1, Lemma 3.2,
Claims 3.4 (self/open/mid), Claim 3.5 and the two counting facts. -/
theorem egawaKKY_of_fine_claims
    (h31 : ∀ {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
      [DecidableRel G.Adj] {k : ℕ} (P : IndexedPairs (Fin k) V) (δ : ℕ),
      Setting G P δ → Lemma31 G P)
    (h32 : ∀ {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
      [DecidableRel G.Adj] {k : ℕ} (P : IndexedPairs (Fin k) V) (δ : ℕ),
      Setting G P δ → Lemma32 G P)
    (h34s : ∀ {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
      [DecidableRel G.Adj] {k : ℕ} (P : IndexedPairs (Fin k) V) (δ : ℕ),
      Setting G P δ → Claim34self G P)
    (h34o : ∀ {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
      [DecidableRel G.Adj] {k : ℕ} (P : IndexedPairs (Fin k) V) (δ : ℕ),
      Setting G P δ → Claim34open G P)
    (h34m : ∀ {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
      [DecidableRel G.Adj] {k : ℕ} (P : IndexedPairs (Fin k) V) (δ : ℕ),
      Setting G P δ → Claim34mid G P)
    (h35 : ∀ {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
      [DecidableRel G.Adj] {k : ℕ} (P : IndexedPairs (Fin k) V) (δ : ℕ),
      Setting G P δ → Claim35 G P)
    (hX : ∀ {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
      [DecidableRel G.Adj] {k : ℕ} (P : IndexedPairs (Fin k) V) (δ : ℕ),
      Setting G P δ → ClaimXcard G P)
    (hD : ∀ {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
      [DecidableRel G.Adj] {k : ℕ} (P : IndexedPairs (Fin k) V) (δ : ℕ),
      Setting G P δ → ClaimDoubleCount G P) :
    EgawaKKY.{u} :=
  egawaKKY_of_claims
    (fun G _ _ P δ S => claimConfigExists_of_lemma31 (h31 G P δ S))
    h32
    (fun G _ _ P δ S => lemma33_of_claims S (h34s G P δ S) (h34o G P δ S) (h34m G P δ S)
      (h35 G P δ S) (hX G P δ S) (hD G P δ S))

end Proved

end KKY
end HadwigerConstant
