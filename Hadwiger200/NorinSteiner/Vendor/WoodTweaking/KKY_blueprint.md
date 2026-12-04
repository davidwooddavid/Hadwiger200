# Blueprint: Kawarabayashi–Kostochka–Yu, upper bound (Section 3) — `EgawaKKY`

Source: K. Kawarabayashi, A. Kostochka, G. Yu, *On sufficient degree conditions for a
graph to be k-linked*, Combin. Probab. Comput. 15 (2006) 685–694, Section 3
(pp. 689–691: setup, Remark 1, Lemma 3.1, Lemma 3.2, Lemma 3.3 with Claims 3.4, 3.5).

Lean target: `HadwigerConstant.TW16.EgawaKKY` (in `HadwigerConstant/TW16Defs.lean`).
Lean interface: `HadwigerConstant/KKYDefs.lean` (namespace `HadwigerConstant.KKY`).
Section numbers `§n` below are referred to in the docstrings of `KKYDefs.lean`.

We prove the **minimum-degree** version directly (not KKY's σ₂ version). This is
simpler in two places: no non-adjacency has to be checked when adding up degrees, and
the case split in the proof of Lemma 3.1 disappears (§4). We also **do not** use KKY's
induction step that deletes a pair `s_k t_k ∈ E(G)`; instead pairs whose terminals are
adjacent are "linked directly" throughout (§2). This avoids induced-subgraph plumbing
and the case `k' = k − 1 = 1`, which lies outside the range `k ≥ 2` of KKY's
Theorem 1.1 (gap K2 in §10).

---------------------------------------------------------------------------------------

## §0. The statement and the reduction to a single bad pairing

`EgawaKKY` says: for every finite `W`, graph `H` on `W`, and `k, δ ∈ ℕ` with

* (H1) `2 ≤ k`, (H2) `3k ≤ n := |W|`, (H3) `δ ≤ deg(x)` for all `x`,
* (H4) `4k ≤ n → n + 2k ≤ 2δ + 3`,
* (H5) `n < 4k → n + 5k ≤ 3δ + 5`,

`H` is `KLinked H k`.

**Norin–Steiner's `KLinked`** (`HadwigerLean/Graph/Linkedness/Massed.lean:199`):
```
KLinked G k := ∀ P : IndexedPairs (Fin k) V, P.DisjointTerminals →
    (∀ i, P.start i ≠ P.finish i) → Nonempty (IndexedLinkage G P)
```
* exactly `k` pairs `(s_i, t_i) = (P.start i, P.finish i)`, `i : Fin k`;
* `DisjointTerminals`: `{s_i,t_i} ∩ {s_j,t_j} = ∅` for `i ≠ j`; together with
  `s_i ≠ t_i` the `2k` terminals are pairwise distinct
  (`terminalFinset_card_eq_two_mul`: `|M| = 2k` where `M := terminalFinset P`);
* `IndexedLinkage G P`: an `s_i–t_i` path for each `i` (`G.Path`), the vertex sets of
  different paths pairwise disjoint (**vertex-disjoint**, which is stronger than
  KKY's "internally disjoint", but our construction gives vertex-disjoint paths);
* if `|V| < 2k` the condition is vacuous (no such `P`). Here `n ≥ 3k` anyway.

So **no folklore reduction is needed**: KKY's remark that "it is enough to consider
lists of distinct `s_1,…,t_k`" is built into `KLinked`. (Paths may contain other
terminals in `KLinked`; ours never do.)

**Reduction.** Fix `W, H, k, δ` with (H1)–(H5) and `P` with distinct terminals.
Suppose for contradiction that `P` has no linkage. This is the standing hypothesis
`KKY.Setting G P δ`:

```
structure Setting (G) (P) (δ) : Prop where
  hP   : P.DisjointTerminals
  hne  : ∀ i, P.start i ≠ P.finish i
  hnot : ¬ Nonempty (IndexedLinkage G P)
  hdeg : ∀ x, δ ≤ G.degree x
  h3k  : 3 * k ≤ n
  h4   : 4 * k ≤ n → n + 2 * k ≤ 2 * δ + 3
  h5   : n < 4 * k → n + 5 * k ≤ 3 * δ + 5
```
(`2 ≤ k` is **not** needed by the argument below.) We derive `False`.

**Fact D (uniform degree bound).** Under `Setting`, `n + 2k ≤ 2δ + 3`,
i.e. `2δ ≥ n + 2k − 3`.
*Proof.* If `n ≥ 4k` this is `h4`. If `n < 4k`, i.e. `n ≤ 4k − 1`, then by `h5`
(times 2), `6δ ≥ 2n + 10k − 10 = (3n + 6k − 9) + (4k − 1 − n) ≥ 3n + 6k − 9`,
so `2δ ≥ n + 2k − 3`. ∎ (Lean: `Setting.two_mul_delta`.)
(This is KKY's Remark 1 in min-degree form. Fact D is the only consequence of the
degree hypotheses used in Lemma 3.2 and Lemma 3.3; Lemma 3.1 uses `h5` itself.)

**Fact D'.** Under `Setting`, `2δ ≤ n + 2k − 4` is impossible, i.e. it is
contradictory to have two vertices `a, b` with `deg a + deg b ≤ n + 2k − 4`, or four
vertices with `deg a + deg b + deg c + deg d ≤ 2n + 4k − 8`. Immediate from Fact D.

---------------------------------------------------------------------------------------

## §1. Notation

* `n = |V|`, `M = terminalFinset P = {s_1,…,s_k,t_1,…,t_k}`, `|M| = 2k`.
* `N(v)` = neighbourhood, `deg v = |N(v)|`, `deg_A(v) = |N(v) ∩ A|` (`TW16.degIn`).
* Pair `i` is **direct** if `s_i t_i ∈ E(G)`. `directs = {i : s_i t_i ∈ E}`,
  `e := |directs|`.
* `cn(i) := (N(s_i) ∩ N(t_i)) \ M` — common neighbours of pair `i` outside `M`
  (KKY's `N_H(M_i)` in the auxiliary bipartite graph `H`).

---------------------------------------------------------------------------------------

## §2. Partial 2-linkages (`Link`) — KKY's matching `P` in `H`

KKY build the bipartite graph `H` with parts `W₁ = {M_1,…,M_k}` and `W₂ = V − M`,
`M_i ~ v` iff `v ∈ N(s_i) ∩ N(t_i)`, and take a maximum matching (size `m`); after the
reduction all pairs are non-edges. Since we keep direct pairs, we use:

**Definition (`Link`).** A *link* is a partial map `mid : [k] → V ∪ {none}` with

* (L1) `mid i = some y` ⇒ pair `i` is **not** direct, `y ∉ M`, `y ∈ N(s_i) ∩ N(t_i)`
  (i.e. `y ∈ cn(i)` and `s_i t_i ∉ E`);
* (L2) `mid` is injective on its support: `mid i = mid j = some y ⇒ i = j`.

Pair `i` is
* **direct** if `s_i t_i ∈ E` (then `mid i = none` by (L1));
* **mid** (matched) if `mid i = some y_i` — linked by the path `s_i y_i t_i`;
* **open** if it is neither: `s_i t_i ∉ E` and `mid i = none`.

`linked(L) = directs ∪ mids(L)`; `μ := |mids(L)|`, `u := |opens(L)|`.

**Fact P (partition).** `u + μ + e = k` (the three classes partition `[k]`).

A link is a matching of `H' := H` restricted to the non-direct pairs, and
`|linked L| = e + μ`. **`L` is maximum** (`Link.Max`) if `|linked L'| ≤ |linked L|`
for every link `L'`; equivalently `μ` is the maximum matching size of `H'`.

**Fact E (existence; proved in Lean as `claimMaxExists`).** A maximum link exists:
the empty link (`mid ≡ none`) is a link, and `|linked L| ≤ k`.

`midVerts(L) = {y_i}`; `|midVerts L| = μ` and `midVerts L ∩ M = ∅`.

---------------------------------------------------------------------------------------

## §3. Hall deficiency (König–Egerváry step) — `ClaimHall`

KKY: "By the König–Egerváry theorem, there is a `Q ⊆ W₁` with
`k − m = |Q| − |N_H(Q)|`." We need only the inequality, for `H'`:

**ClaimHall.** If `L` is maximum, there is `Q ⊆ [k]` consisting of non-direct pairs
with `|R| + u ≤ |Q|`, where `R := ⋃_{i ∈ Q} cn(i)` (`R = N_{H'}(Q)`).

*Proof (via Hall's theorem, `Finset.all_card_le_biUnion_card_iff_existsInjective`).*
If `u = 0` take `Q = ∅`. Let `u ≥ 1`, `d := u − 1`. Let `ι` = the non-direct pairs
(`|ι| = k − e = u + μ`). Consider the sets
`T(i) := cn(i) ⊔ D ⊆ V ⊕ Fin d` (`D` = `d` dummy vertices, all in every `T(i)`).
Suppose, for contradiction, that every `Q ⊆ ι` has `|R(Q)| + u > |Q|`, i.e.
`|R(Q)| + d ≥ |Q|`. Then Hall's condition holds for `T`: for `Q = ∅` trivially, for
`Q ≠ ∅`, `|⋃_{i∈Q} T(i)| = |R(Q)| + d ≥ |Q|`. Hall gives an injective
`f : ι → V ⊕ Fin d` with `f(i) ∈ T(i)`. At most `d` indices are mapped into `D`
(injectivity), so the set `J = {i : f(i) ∈ V}` has `|J| ≥ |ι| − d = u + μ − u + 1 =
μ + 1`. Define the link `L'` with `mid' i = f(i)` for `i ∈ J`, `none` otherwise:
(L1) holds since `f(i) ∈ cn(i)` and `i` is non-direct; (L2) by injectivity of `f`.
Then `|linked L'| = e + |J| ≥ e + μ + 1 > |linked L|`, contradicting maximality. ∎

---------------------------------------------------------------------------------------

## §4. Lemma 3.1 — room for the free vertices

KKY: `n ≥ 4k − m`. In our setting (`m ↔ μ`, with `e` direct pairs) the needed
statement is that there are at least `2u` vertices outside `M ∪ midVerts(L)`:

**Lemma 3.1 (`Lemma31`).** If `L` is maximum then `2k + μ + 2u ≤ n`.
(For `e = 0`: `μ + u = k`, so this is `n ≥ 4k − μ`, KKY's statement.)

*Proof.* If `u = 0`: `M` and `midVerts L` are disjoint, of sizes `2k` and `μ`, so
`2k + μ ≤ n`. Let `u ≥ 1` and suppose `n < 2k + μ + 2u`. Since `μ + u ≤ k`
(Fact P), `n < 2k + μ + 2u ≤ 4k`, so `h5` gives
(a) `2n + 10k ≤ 6δ + 10`.
Take `Q, R` from ClaimHall: `Q` non-direct, `|R| + u ≤ q := |Q|`. Put `S := V − M − R`.
* `R ∩ M = ∅`, so `|S| = n − 2k − |R| ≥ n − 2k − q + u`.
* `q ≥ u ≥ 1`, so `Q ≠ ∅`; fix `i ∈ Q`.
* `q ≤ k` (as `Q ⊆ [k]`), and `n ≥ 3k`, so `|S| ≥ 3k − 2k − q + u ≥ u ≥ 1`;
  fix `x ∈ S`. (KKY do not mention that `S, Q ≠ ∅`.)
* **(3.1)** `deg s_i + deg t_i ≤ 2(n − 2) − |S|`: `N(s_i), N(t_i) ⊆ V − {s_i,t_i}`
  (`s_i t_i ∉ E` as `i` is non-direct, no loops); a vertex `v ∈ S` adjacent to both
  would be in `cn(i) ⊆ R`, impossible; so
  `deg s_i + deg t_i = |N(s_i) − S| + |N(t_i) − S| + (|N(s_i)∩S| + |N(t_i)∩S|)
   ≤ 2(n − 2 − |S|) + |S|`.
* `deg x ≤ n − 1 − q`: `x ∉ M`, `x ∉ R`; for each `j ∈ Q`, `x` is not adjacent to
  both `s_j, t_j` (else `x ∈ cn(j) ⊆ R`), so `|N(x) ∩ M| ≤ 2k − q`; and
  `|N(x) − M| ≤ n − 2k − 1` (`x ∉ N(x)`).
* Hence, with `deg ≥ δ`:
  `6δ ≤ 2·deg x + 2(deg s_i + deg t_i) ≤ 2(n − 1 − q) + 2(2n − 4 − |S|)
      ≤ 2(n − 1 − q) + 2(2n − 4 − (n − 2k − q + u)) = 4n + 4k − 10 − 2u`.
* With (a): `2n + 10k − 10 ≤ 4n + 4k − 10 − 2u`, i.e. `n ≥ 3k + u`.
* But `n < 2k + μ + 2u ≤ 2k + (k − u) + 2u = 3k + u`. Contradiction. ∎

(KKY's proof uses σ₂ and therefore needs a case split on whether `s_1` has a neighbour
`y ∈ S`, plus non-adjacency of each pair whose degrees are added; with min-degree we
just use `δ ≤ deg x` twice. KKY's version: assume `n ≤ 4k − m − 1`; case "s_1 has no
neighbour in `S`": `deg s_1 + deg x ≤ n − 3 + k + m ≤ n + 2k − 4`; else
`3σ₂ ≤ 2(n + 5k − 6)`.)

---------------------------------------------------------------------------------------

## §5. Configurations (KKY's assignment `A`) and optimality

**Definition (`Config`).** A configuration `c` is a link `L = c.link` together with
`z, z' : [k] → V` such that for open pairs (junk values elsewhere):
* (C1) `z_i, z'_i ∉ M`, `z_i ≠ z'_i`;
* (C2) `z_i, z'_i ∉ midVerts(L)`;
* (C3) for distinct open `i ≠ j`: `{z_i, z'_i} ∩ {z_j, z'_j} = ∅`.

`Z'(c) = {z_i, z'_i : i open}`; `Z = V − M − midVerts(L)` (KKY's `Z`), `Z' ⊆ Z`.

* `good(c) = Σ_{i open} ([s_i z_i ∈ E] + [t_i z'_i ∈ E])` — KKY's "edges `z_i s_i`
  and `z'_i t_i`".
* `zz(c) = Σ_{i open} [z_i z'_i ∈ E]`.
* **`c` is optimal** (`Config.Opt`) if
  (O1) `c.link` is maximum;
  (O2) `good(c') ≤ good(c)` for every configuration `c'` with `c'.link` maximum;
  (O3) `zz(c') ≤ zz(c)` for every configuration `c'` with `c'.link` maximum and
       `good(c') = good(c)`.

This lexicographic optimum is exactly KKY's choice: first a maximum matching
(`m` maximal), then an assignment with as many `z_is_i, z'_it_i` edges as possible
(Lemma 3.2), then, among those, as many `z_iz'_i` edges as possible (Lemma 3.3).
**Note (gap K4):** the optimisation ranges over *all* maximum links (KKY's swaps in
Lemma 3.2 Case 1 and Claim 3.4 Subcase 2.2 change the matching `P`), not a fixed one.

**ClaimConfigExists.** Some configuration has a maximum link.
*Proof.* Take a maximum link `L` (Fact E). By Lemma 3.1, `|Z| = n − 2k − μ ≥ 2u`
(`Z = V − M − midVerts L`, `|M ∪ midVerts L| = 2k + μ`). Choose an injection
`opens(L) × {0,1} ↪ Z` and set `z_i, z'_i` to the images of `(i,0), (i,1)` (junk,
e.g. `s_i`, elsewhere). (C1)–(C3) follow from injectivity and `Z ∩ (M ∪ midVerts) = ∅`.∎

**ClaimOptExists (proved in Lean from ClaimConfigExists, `claimOptExists`).**
An optimal configuration exists: `good ≤ 2k`, `zz ≤ k`; maximise `good` over the
non-empty set of configurations with maximum link (`Nat.findGreatest`), then `zz`.

**Swap facts** used below (all immediate from the definitions):
* (S1) *Replacing a free value.* If `c` is a configuration, `i` open and
  `w ∉ M ∪ midVerts(L) ∪ Z'(c)`, then setting `z_i := w` (resp. `z'_i := w`) gives a
  configuration with the same link. Only the terms of pair `i` in `good`, `zz` change.
* (S2) *Exchanging two free values.* Exchanging the values in two slots
  (`z_i ↔ z_j`, `z_i ↔ z'_j`, `z'_i ↔ z'_j`, including `z_i ↔ z'_i`) gives a
  configuration with the same link.
* (S3) *Exchanging a free value with a mid.* If `j` is mid with `y = y_j`, `i` open
  and `w ∈ {z_i, z'_i}` lies in `cn(j)`, then setting `mid j := w` and replacing `w` by
  `y` in its slot gives a configuration; its link has the same `linked` set, so it is
  still maximum.
* (S4) *Linking an open pair.* If `i` is open and `v ∈ cn(i)` is not in
  `midVerts(L)`, then `mid i := v` gives a link with `|linked| + 1`. If moreover `j`
  is mid with `y = y_j ∈ cn(i)` and `w ∈ cn(j) − midVerts(L)`, `w ≠ y`, then
  `mid i := y, mid j := w` gives a link with `|linked| + 1`. Both contradict (O1).

In particular, for a configuration `c` with maximum link and an open pair `i`
((S4), first form):
* (N1) no `v ∈ Z = V − M − midVerts(L)` lies in `cn(i)`, i.e. is adjacent to both
  `s_i` and `t_i`. This applies to `v = z_j, z'_j` for every open `j` (including
  `j = i`) and to every `v ∈ Z − Z'`.

---------------------------------------------------------------------------------------

## §6. Lemma 3.2 — all `z`-edges present

**Lemma 3.2 (`Lemma32`).** If `c` is optimal and `i` is open then `s_i z_i ∈ E` and
`t_i z'_i ∈ E`.

*Proof* (uses only (O1), (O2), Fact D). We prove `s_{i₀} z_{i₀} ∈ E` for open `i₀`;
the `t`-side is symmetric (exchange the roles of `s ↔ t` and `z ↔ z'` throughout).
Write `s = s_{i₀}`, `t = t_{i₀}`, `z = z_{i₀}`, `z' = z'_{i₀}`, and suppose `sz ∉ E`.

**Claim (3.2).** `|N(s) − M| ≤ |M − N(z)| − 1`.
We define an injection `f : N(s) − M → (M − N(z)) − {s}`. Let `w ∈ N(s) − M`.
* `w ≠ z` (as `sz ∉ E`).
* (a) If `w ∉ midVerts(L) ∪ Z'`: by (S1) set `z := w`; `good` increases by 1
  (`s w ∈ E`, `s z ∉ E`), contradicting (O2). So this case does not occur.
* (b) `w = y_j` for a mid pair `j` (`j ≠ i₀`). If `z` is adjacent to both `s_j, t_j`
  then by (S3) set `mid j := z`, `z := w`: `good` increases by 1, contradiction. So
  one of `s_j, t_j` is not adjacent to `z`; let `f(w)` be such a vertex.
* (c) `w = z'_j` for an open `j` (possibly `j = i₀`). If `z t_j ∈ E`, exchange
  `z ↔ z'_j` (S2): new `z_{i₀} = w ∈ N(s)` and new `z'_j = z ∈ N(t_j)`; before, slot
  `(i₀, s)` contributed 0 and slot `(j, t)` at most 1; after, both contribute 1, so
  `good` increases (for `j = i₀`: the two slots of pair `i₀`, same computation).
  Contradiction; so `z t_j ∉ E`; let `f(w) = t_j`.
* (d) `w = z_j` for an open `j ≠ i₀` (**omitted by KKY**). If `z s_j ∈ E`, exchange
  `z ↔ z_j`: slots `(i₀,s)` and `(j,s)` both become 1; contradiction. So
  `z s_j ∉ E`; let `f(w) = s_j`.
`f` is injective: `f(w) ∈ {s_j, t_j}` where `j` is the unique pair with
`w ∈ {y_j, z_j, z'_j}`, and `f(z_j) = s_j`, `f(z'_j) = t_j`, `f(y_j) ∈ {s_j,t_j}`;
distinct `w` give distinct `(j, side)`, since `y_j, z_j, z'_j` are pairwise distinct
and belong to only one pair (L2, C1–C3). `f(w) ≠ s`: in (b) `j ≠ i₀`
(`i₀` is not mid), in (c) `f(w) = t_j ≠ s`, in (d) `j ≠ i₀`. And `s ∈ M − N(z)`.
Hence `|N(s) − M| ≤ |M − N(z) − {s}| = |M − N(z)| − 1`. ∎

**Count.**
* `deg s = |N(s) − M| + |N(s) ∩ M| ≤ (|M − N(z)| − 1) + (2k − 2)`, since
  `s, t ∉ N(s)` (no loop; `st ∉ E` as `i₀` is open — this is where non-directness is
  needed, cf. KKY's reduction).
* `deg z = |N(z) ∩ M| + |N(z) − M| ≤ |N(z) ∩ M| + (n − 2k − 1)` (`z ∉ M`, `z ∉ N(z)`).
* Sum: `deg s + deg z ≤ |M| − 1 + 2k − 2 + n − 2k − 1 = n + 2k − 4`.
* `2δ ≤ n + 2k − 4` contradicts Fact D. ∎

(KKY: "`deg(s₁) + deg(z₁) ≤ 2(n − 2) − |V − M| = n − 4 + 2k`"; the `−4` silently uses
`f(w) ≠ s₁`, gap K5.)

---------------------------------------------------------------------------------------

## §7. Lemma 3.3 — all `zz'`-edges present (Claims 3.4, 3.5)

**Lemma 3.3 (`Lemma33`).** If `c` is optimal and `i` is open then `z_i z'_i ∈ E`.

*Setup.* Let `c` be optimal, `i₀` open, and suppose `z_{i₀} z'_{i₀} ∉ E`.
Write `s, t, z, z'` for `s_{i₀}, t_{i₀}, z_{i₀}, z'_{i₀}`. Blocks:
* `X_j = {s_j, t_j, z_j, z'_j}` for open `j` (4 distinct vertices);
* `X_j = {s_j, t_j, y_j}` for mid `j` (3 distinct vertices);
* `X_j = {s_j, t_j}` for direct `j` (2 vertices) — **new** (KKY have no direct pairs);
* `X = ⋃_j X_j`; the `X_j` are pairwise disjoint, so
  **(Xcard)** `|X| = 4u + 3μ + 2e`.
* `X₀ := X_{i₀} = {s,t,z,z'}`; for a set `B`, `k(B) := Σ_{x ∈ X₀} deg_B(x)`
  (KKY's `k_j = k(X_j)`).
* `V − X = Z − Z'` (vertices outside `M`, not mids, not assigned).

Note: Lemma 3.3 does **not** need Lemma 3.2 (contrary to KKY's presentation: the
swaps below only need `good(c') ≥ good(c)`, then (O2) forces equality and (O3)
applies). Lemma 3.2 is needed only for the final linkage (§8).

**"Better" test (B).** A configuration `c'` with maximum link, `good(c') ≥ good(c)`
and `zz(c') > zz(c)` contradicts optimality: (O2) gives `good(c') = good(c)`, then (O3)
gives `zz(c') ≤ zz(c)`.

**Claim 3.4-self (`Claim34self`, KKY "`k₁ = 4`").** `k(X₀) ≤ 4`.
The only possible edges inside `X₀` are `sz` and `tz'`: `st ∉ E` (open), `zz' ∉ E`
(assumption), `sz' ∉ E` and `tz ∉ E` (else `z'` resp. `z` would be a common
neighbour of `s, t` in `Z`; link pair `i₀` through it, (S4), contradicting (O1)).
So `k(X₀) = 2·|E(X₀)| ≤ 4`. (KKY say "exactly one neighbour each", which also uses
Lemma 3.2; only `≤ 4` is needed.)

**Claim 3.4-open (`Claim34open`, KKY Case 1).** If `j ≠ i₀` is open then
`k(X_j) ≤ 12`.
* `z` is not adjacent to both `s_j, t_j` (else (S4): `mid j := z`, contradiction), so
  `deg_{X_j}(z) ≤ 3`; likewise `deg_{X_j}(z') ≤ 3`.
* `z_j` is not adjacent to both `s, t`, nor is `z'_j` ((S4) for pair `i₀`), so
  `deg_{X_j}(s) + deg_{X_j}(t) = Σ_{y ∈ X_j} |N(y) ∩ {s,t}| ≤ 2 + 2 + 1 + 1 = 6`.
* Total `≤ 3 + 3 + 6 = 12`.

**Claim 3.4-mid (`Claim34mid`, KKY Case 2).** If `j` is mid, `y = y_j`, then
`k(X_j) ≤ 10`. Trivially each `deg_{X_j}(x) ≤ 3`.
* *Subcase 2.1: `sy, ty ∈ E`.* If `z` is adjacent to both `s_j, t_j`, then
  (S4, second form) `mid i₀ := y`, `mid j := z` gives a larger link; contradiction. So
  `deg_{X_j}(z) ≤ 2`; likewise `deg_{X_j}(z') ≤ 2`. Total `≤ 3 + 3 + 2 + 2 = 10`.
* *Subcase 2.2: `sy ∉ E`.* Then `deg_{X_j}(s) ≤ 2`. If all four of
  `z's_j, z't_j, zy, ty` are edges, apply (S3): `mid j := z'`, `z'_{i₀} := y`. Its
  link is maximum; `good` does not decrease (slot `(i₀,t)`: `ty ∈ E`, so it is 1 now);
  `zz` increases (`zy ∈ E`, before `zz' ∉ E`). Contradiction by (B). So one fails:
  - `z' s_j ∉ E` or `z' t_j ∉ E`: `deg_{X_j}(z') ≤ 2`, total `≤ 2+3+3+2 = 10`;
  - `zy ∉ E`: `deg_{X_j}(z) ≤ 2`, total `≤ 2+3+2+3 = 10`;
  - `ty ∉ E`: `deg_{X_j}(t) ≤ 2`, total `≤ 2+2+3+3 = 10`.
* *Subcase 2.3: `ty ∉ E`* (**omitted by KKY**, symmetric to 2.2). Then
  `deg_{X_j}(t) ≤ 2`; if all of `z s_j, z t_j, z'y, sy` are edges, apply (S3):
  `mid j := z`, `z_{i₀} := y` (`sy ∈ E` keeps `good`, `z'y ∈ E` raises `zz`);
  contradiction. So one fails, and the total is `≤ 10` as before.
Subcases 2.1–2.3 are exhaustive.

**Claim 3.4-direct (`Claim34direct`, new).** If `j` is direct then `k(X_j) ≤ 8`
(`|X₀| ≤ 4`, `|X_j| = 2`).

**Claim 3.5 (`Claim35`).** For every `v ∉ X`, `deg_{X₀}(v) ≤ 2`.
`v ∈ Z − Z'`. Forbidden neighbour pairs of `v` in `X₀`:
* `{s, t}`: else (S4) `mid i₀ := v`, contradiction with (O1);
* `{s, z'}`: else (S1) `z := v`; `good` does not drop (`sv ∈ E`), `zz` increases
  (`vz' ∈ E`, `zz' ∉ E`); contradiction by (B);
* `{t, z}`: else (S1) `z' := v`, symmetric.
Every 3-subset of `{s,t,z,z'}` contains one of these pairs
(`{s,t,·}` ⊇ `{s,t}`; `{s,z,z'}` ⊇ `{s,z'}`; `{t,z,z'}` ⊇ `{t,z}`). ∎

**Double counting (`ClaimDoubleCount`).**
`F := Σ_{x ∈ X₀} deg x = Σ_{v ∈ V − X} deg_{X₀}(v) + Σ_j k(X_j)`.
(For each `x`, `N(x)` is the disjoint union of `N(x) − X` and the `N(x) ∩ X_j`;
and `Σ_{x∈X₀} |N(x) − X| = Σ_{v ∉ X} |N(v) ∩ X₀|` by symmetry of adjacency.)

**Proof of Lemma 3.3.**
`F ≤ 2(n − |X|) + k(X₀) + Σ_{j open, ≠ i₀} k(X_j) + Σ_{j mid} k(X_j) + Σ_{j direct} k(X_j)
   ≤ 2(n − 4u − 3μ − 2e) + 4 + 12(u − 1) + 10μ + 8e = 2n + 4(u + μ + e) − 8 = 2n + 4k − 8`
(Fact P, Xcard, `u ≥ 1` as `i₀` is open). And `F ≥ 4δ` (`|X₀| = 4`). So
`2δ ≤ n + 2k − 4`, contradicting Fact D. ∎
(KKY: `F ≤ 2(n − |X|) + 4 + 12(k − m − 1) + 10m = 2n + 4k − 8`.)

---------------------------------------------------------------------------------------

## §8. The final linkage (`claimFinalLinkage`, proved in Lean)

If `c` is a configuration with `s_i z_i, z_i z'_i, z'_i t_i ∈ E` for every open `i`,
then `P` has a linkage:
* direct `i`: path `s_i t_i`;
* mid `i`: path `s_i y_i t_i`;
* open `i`: path `s_i z_i z'_i t_i`.
These are paths (vertices distinct: `y_i, z_i, z'_i ∉ M`, `z_i ≠ z'_i`) and pairwise
vertex-disjoint (distinct terminals; L2; C2; C3). In Lean: build a TW16 partial
linkage `PL` with these vertex lists (all of length `≤ 4 ≤ 6`, interiors outside `M`)
and apply `TW16.claimA2`.

---------------------------------------------------------------------------------------

## §9. Assembly (`egawaKKY_of_claims`, proved in Lean)

Given `Setting G P δ`: ClaimConfigExists ⇒ (ClaimOptExists, proved) an optimal `c`;
Lemma 3.2 and Lemma 3.3 ⇒ the hypothesis of §8 ⇒ a linkage, contradicting `hnot`.
Hence every bad pairing is impossible, i.e. `KLinked H k`, for every `H` satisfying
(H2)–(H5): this is `EgawaKKY` ((H1) unused).

Dependency graph of the claim `Prop`s (`KKYDefs.lean`; "proved" = proved there):
```
ClaimHall ──> Lemma31 ──[claimConfigExists_of_lemma31, proved; uses claimMaxExists]──>
   ClaimConfigExists ──[claimOptExists, proved]──> optimal c
Lemma32 (Fact D)
Claim34self, Claim34open, Claim34mid, Claim35, ClaimXcard, ClaimDoubleCount
   (+ claim34direct, proved) ──[lemma33_of_claims, proved; Fact D, Fact P]──> Lemma33
optimal c + Lemma32 + Lemma33 ──[claimFinalLinkage, proved]──> linkage, contradiction
egawaKKY_of_claims (proved):      ClaimConfigExists, Lemma32, Lemma33 ⇒ EgawaKKY
egawaKKY_of_fine_claims (proved): Lemma31, Lemma32, Claim34self/open/mid, Claim35,
                                  ClaimXcard, ClaimDoubleCount ⇒ EgawaKKY
```
`ClaimHall` and `Claim34*`, `Claim35`, `Lemma32` use only maximality / optimality and
(for `Lemma32`) Fact D; `Lemma31` uses `ClaimHall` and `h5`; `ClaimXcard`,
`ClaimDoubleCount` are pure counting (need distinct terminals).

---------------------------------------------------------------------------------------

## §10. Gaps / deviations from KKY

* **K1 (σ₂ vs δ).** KKY prove the σ₂ (Ore-type) bound `R(n,k)` and derive `D = ⌈R/2⌉`.
  We prove the min-degree bound directly, which removes the case split in Lemma 3.1
  and all non-adjacency checks for added degree pairs. For integer `δ`, TW's
  conditions (H4), (H5) are equivalent to `δ ≥ D(n,k)` (checked in the task
  statement), but we never need `D`: only (H5) (Lemma 3.1) and Fact D are used.
* **K2 (edge pairs).** KKY delete an adjacent pair `s_k t_k` and induct
  (`G' = G − s_k − t_k`, `k' = k − 1`). For `k = 2` this lands at `k' = 1`, outside
  Theorem 1.1's range `k ≥ 2` (harmless, but unstated). We instead keep adjacent pairs
  as "direct" pairs throughout: they never use extra vertices, contribute blocks
  `X_j = {s_j,t_j}` with `k(X_j) ≤ 8 = 4·|X_j|`, exactly the same excess `+4` as KKY's
  blocks (`12 − 2·4 = 10 − 2·3 = 8 − 2·2 = 4`), and Lemma 3.1 becomes
  `n ≥ 2k + μ + 2u`.
* **K3 (König–Egerváry).** KKY's "`k − m = |Q| − |N_H(Q)|`" is the deficiency
  version of Hall; we need only `|N_H(Q)| + u ≤ |Q|` and prove it from Hall's theorem
  by adding `u − 1` dummy vertices (§3). KKY do not note that `Q ≠ ∅` and `S ≠ ∅`
  (needed to pick `M_i ∈ Q` and `x ∈ S`); both follow from `u ≥ 1` and `n ≥ 3k` (§4).
* **K4 (what is optimised).** The swaps in Lemma 3.2 Case 1 and Claims 3.4 (2.1, 2.2)
  change the matching; the optimisation must be over all maximum matchings and all
  assignments (our `Config.Opt`, lexicographic `(|linked|, good, zz)`).
* **K5 (Lemma 3.2).** KKY's Case 2 treats only `w = z'_i`; the case `w = z_i`
  (`i ≠ 1`) is analogous (§6 (d)). The count `n + 2k − 4` needs `f(w) ≠ s₁`
  (otherwise one only gets `n + 2k − 3`, which is not a contradiction for `n ≥ 4k`).
  The `t`-side (`z'_i t_i ∈ E`) is "by symmetry".
* **K6 (Claim 3.4).** Subcase 2.2 covers only `s₁ y_i ∉ E`; `t₁ y_i ∉ E` is symmetric
  (§7, Subcase 2.3). KKY write `k_j` for `k_i` (typo). In Case 1 the four non-edges
  are distinct incidences `(z₁,·), (z'₁,·), (·,z_i), (·,z'_i)`.
* **K7 (`k₁ = 4`).** Requires `s₁t₁ ∉ E` (reduction), `z₁z'₁ ∉ E` (assumption) and
  `s₁z'₁, t₁z₁ ∉ E` (maximality of `m`); only `k₁ ≤ 4` is needed.
* **K8 (Claim 3.5).** KKY: "we can swap `v` with either `z₁` or `z'₁`". Precisely, the
  three forbidden pairs are `{s,t}` (maximality of `m`), `{s,z'}` and `{t,z}`
  (better assignment), and every 3-subset of `X₀` contains one (§7).
* **K9 (Lemma 3.3 independent of Lemma 3.2).** The count in Lemma 3.3 never uses
  `s_iz_i, t_iz'_i ∈ E`; Lemma 3.2 is used only to build the final linkage.
* **K10.** "`N(A + z₁) ∩ (B + z'₁) = ∅`" in KKY's Lemma 3.3 is never used.
* **K11 (final contradiction).** KKY: "`F ≥ 2σ₂ ≥ 4δ`, contradiction to (1.1) and
  (1.2)". In min-degree form: `4δ ≤ F ≤ 2n + 4k − 8` contradicts Fact D, which holds in
  both ranges (for `n ≤ 4k − 1` it follows from (H5)).
