import HadwigerConstant.NorinSteiner.Vendor.Graph.Linkedness.ShortCoreFinal
import Mathlib

/-!
# Thomas–Wollan, Theorem 1.6: definitions and claim interfaces

Source: R. Thomas, P. Wollan, *An improved linear edge bound for graph linkages*,
Europ. J. Combin. 26 (2005) 309–324, Section 4.  Blueprint:
`HadwigerConstant/TW16_blueprint.md` (section numbers `§n` below refer to it).

This file contains

* the black box `EgawaKKY` (TW Theorem 4.1) and the targets `Theorem16`,
  `Theorem16Strong`;
* the objects of TW's proof: partial linkages `PL` (as vertex lists), minimality,
  the sets `S_i, T_i` (`PL.nbr`), `S̄_i, T̄_i` (`PL.cl`), flips, proper flips,
  `i`-relatedness, `S̃_i, T̃_i` (`PL.tl`), optimal linkages (`Opt`), relatedness
  modulo `W`, treacherous vertices, the choices `(L_a, v_a)` of TW p. 321 (`Choice`)
  and `R̃` (`Rt`);
* every claim of the blueprint as a `Prop`-valued definition `ClaimXX`;
* a few proved structural lemmas: `PL.ext`, the empty partial linkage, existence of
  a minimal partial linkage (A1), minimality bookkeeping (A5), the abstract
  reordering lemma (R0), the cases `k = 0, 1`, and the reduction of `Theorem16`
  to `Theorem16Strong` and of `Theorem16Strong` to the `k ≥ 2` core statement
  `MainCore`.

## Conventions for the claim `Prop`s

All claims about a fixed graph and a fixed bad pairing are `Prop`s
`ClaimXX G P` (or `ClaimXX O`, `ClaimXX C` for claims about an optimal linkage
`O : Opt G P` or a choice `C : Choice O`).  They do **not** include the standing
hypotheses; those are bundled in `Setting G P`.  The intended theorem shape is
```
theorem claimXX (S : Setting G P) (hYY : ClaimYY G P) ... : ClaimXX G P
```
where the `ClaimYY` are the earlier claims, plus
`EgawaKKY.{u}` where Theorem 4.1 is used.  Sides are `Bool`:
`b = true` is the `S`-side (`s_i`), `b = false` the `T`-side (`t_i`).
-/

namespace HadwigerConstant
namespace TW16

open HadwigerLean HadwigerLean.Linkedness

set_option linter.unusedSectionVars false

universe u

/-! ## Black box and targets -/

/-- **TW Theorem 4.1** (Egawa et al.; Kawarabayashi–Kostochka–Yu), stated exactly:
for `k ≥ 2`, a graph `H` on `n ≥ 3k` vertices with minimum degree (at least) `δ` is
`k`-linked provided `2δ ≥ n + 2k - 3` when `n ≥ 4k`, and `3δ ≥ n + 5k - 5` when
`n < 4k`.  Over `ℕ` these read `n + 2k ≤ 2δ + 3` and `n + 5k ≤ 3δ + 5`. -/
def EgawaKKY : Prop :=
  ∀ (W : Type u) [Fintype W] [DecidableEq W] (H : SimpleGraph W) [DecidableRel H.Adj]
    (k δ : ℕ), 2 ≤ k → 3 * k ≤ Fintype.card W → (∀ x, δ ≤ H.degree x) →
    (4 * k ≤ Fintype.card W → Fintype.card W + 2 * k ≤ 2 * δ + 3) →
    (Fintype.card W < 4 * k → Fintype.card W + 5 * k ≤ 3 * δ + 5) →
    KLinked H k

/-- **TW Theorem 1.6**, in the form of Norin–Steiner's
`HadwigerLean.Linkedness.exists_kLinked_induced_of_order_le_sixteen_mul`
(with `8k, 16k` replaced by `5k, 10k`).  No hypothesis `1 ≤ k` is needed: for
`k = 0` the hypotheses are contradictory (`Nonempty V` and `card V ≤ 0`).
`Nonempty V` is needed (otherwise `T.Nonempty` fails). -/
def Theorem16 : Prop :=
  ∀ {V : Type u} [Fintype V] [Nonempty V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ),
    (∀ x, 5 * k ≤ G.degree x) → Fintype.card V ≤ 10 * k →
    ∃ T : Finset V, T.Nonempty ∧ T.card ≤ 10 * k ∧ KLinked (G.induce (T : Set V)) k

/-- Stronger form: the `k`-linked induced subgraph has at least `2k` vertices
(TW's notion of `k`-linked includes this; Norin–Steiner's `KLinked` does not).
`theorem16_of_strong` derives `Theorem16`. -/
def Theorem16Strong : Prop :=
  ∀ {V : Type u} [Fintype V] [Nonempty V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ),
    (∀ x, 5 * k ≤ G.degree x) → Fintype.card V ≤ 10 * k →
    ∃ T : Finset V, 2 * k ≤ T.card ∧ T.card ≤ 10 * k ∧ KLinked (G.induce (T : Set V)) k

variable {V : Type u} [Fintype V] [DecidableEq V]

/-! ## Partial linkages (§2, D1–D4) -/

/-- The per-index conditions of D1 on a vertex list `l` for index `j`:
`l = []` (index `j` unresolved), or `l` is the vertex sequence of an
`s_j`–`t_j` path with at most six vertices whose entries other than its ends avoid
the terminal set `X`. (`s_j ≠ t_j` comes from `Setting`, so a nonempty `l` has
length `≥ 2`.) -/
structure PathOK (G : SimpleGraph V) {k : ℕ} (P : IndexedPairs (Fin k) V) (j : Fin k)
    (l : List V) : Prop where
  chain : l.IsChain G.Adj
  nodup : l.Nodup
  head : l ≠ [] → l.head? = some (P.start j)
  last : l ≠ [] → l.getLast? = some (P.finish j)
  short : l.length ≤ 6
  avoid : ∀ x ∈ l, x ∈ terminalFinset P → x = P.start j ∨ x = P.finish j

/-- A TW partial linkage (D1): for each index `j` a list `seq j` satisfying
`PathOK`, the lists being pairwise vertex-disjoint. `seq j = []` iff `j` is
unresolved; then `s_j, t_j` are singleton components. -/
structure PL (G : SimpleGraph V) {k : ℕ} (P : IndexedPairs (Fin k) V) where
  seq : Fin k → List V
  ok : ∀ j, PathOK G P j (seq j)
  disj : ∀ j j', j ≠ j' → ∀ x ∈ seq j, x ∉ seq j'

namespace PL

variable {G : SimpleGraph V} {k : ℕ} {P : IndexedPairs (Fin k) V}

/-- Two partial linkages with the same lists are equal. -/
@[ext] theorem ext {L L' : PL G P} (h : L.seq = L'.seq) : L = L' := by
  cases L; cases L'; cases h; rfl

/-- The partial linkage with every index unresolved. -/
def empty (G : SimpleGraph V) (P : IndexedPairs (Fin k) V) : PL G P where
  seq := fun _ => []
  ok := fun _ =>
    { chain := List.isChain_nil
      nodup := List.nodup_nil
      head := fun h => absurd rfl h
      last := fun h => absurd rfl h
      short := by simp
      avoid := by simp }
  disj := by simp

/-- `U(L)`: the resolved indices. -/
def used (L : PL G P) : Finset (Fin k) := Finset.univ.filter (fun j => L.seq j ≠ [])

/-- `V(L) = X ∪ ⋃_j V(p_j)`. -/
noncomputable def verts (L : PL G P) : Finset V :=
  terminalFinset P ∪ Finset.univ.biUnion (fun j => (L.seq j).toFinset)

/-- `tot(L)`: the total number of edges of the paths. -/
def totLen (L : PL G P) : ℕ := ∑ j, ((L.seq j).length - 1)

/-- The block `B_j(L)` (D2): the path of `j`, or `{s_j, t_j}` if `j` is unresolved. -/
def block (L : PL G P) (j : Fin k) : Finset V :=
  if L.seq j = [] then {P.start j, P.finish j} else (L.seq j).toFinset

/-- TW minimality (D4): no partial linkage has more resolved indices, and among those
with equally many, none has smaller total length. -/
def Minimal (L : PL G P) : Prop :=
  ∀ L' : PL G P, L'.used.card ≤ L.used.card ∧
    (L'.used.card = L.used.card → L.totLen ≤ L'.totLen)

end PL

/-- The terminal of pair `i` on side `b` (`true` = `s_i`, `false` = `t_i`). -/
def term {k : ℕ} (P : IndexedPairs (Fin k) V) (i : Fin k) : Bool → V
  | true => P.start i
  | false => P.finish i

@[simp] theorem term_true {k : ℕ} (P : IndexedPairs (Fin k) V) (i : Fin k) :
    term P i true = P.start i := rfl

@[simp] theorem term_false {k : ℕ} (P : IndexedPairs (Fin k) V) (i : Fin k) :
    term P i false = P.finish i := rfl

/-- Degree of `v` into a set `A`: `deg_A(v) = |N(v) ∩ A|`. -/
noncomputable def degIn (G : SimpleGraph V) [DecidableRel G.Adj] (A : Finset V) (v : V) : ℕ :=
  (G.neighborFinset v ∩ A).card

namespace PL

variable {G : SimpleGraph V} [DecidableRel G.Adj] {k : ℕ} {P : IndexedPairs (Fin k) V}

/-! ## The sets `S_i, T_i, S̄_i, T̄_i` (D5) -/

/-- `S_i(L)` (`b = true`) / `T_i(L)` (`b = false`): neighbours of the terminal outside
`V(L)`. -/
noncomputable def nbr (L : PL G P) (i : Fin k) (b : Bool) : Finset V :=
  G.neighborFinset (term P i b) \ L.verts

/-- `S̄_i(L)` / `T̄_i(L)`: vertices outside `V(L)` that lie in, or have a neighbour in,
`nbr L i b`. -/
noncomputable def cl (L : PL G P) (i : Fin k) (b : Bool) : Finset V := by
  classical
  exact Finset.univ.filter (fun x => x ∉ L.verts ∧
    (x ∈ L.nbr i b ∨ ∃ y ∈ L.nbr i b, G.Adj x y))

/-! ## Flips (D6, D7) -/

/-- `v` is adjacent to the three consecutive entries at positions `m-1, m, m+1` of
`p_j`, with `m` internal. -/
def Window (L : PL G P) (v : V) (j : Fin k) (m : ℕ) : Prop :=
  1 ≤ m ∧ m + 1 < (L.seq j).length ∧
    ∀ c, m ≤ c + 1 → c ≤ m + 1 → ∀ x, (L.seq j)[c]? = some x → G.Adj v x

/-- `L'` is the `v`-flip of `L` at position `(j, m)` (D6): `v ∉ V(L)` sees the window
at `(j, m)` and `p'_j = p_j[m ↦ v]`, all other lists unchanged. The middle of the base
is `(L.seq j)[m]?`. -/
structure IsFlip (L L' : PL G P) (v : V) (j : Fin k) (m : ℕ) : Prop where
  out : v ∉ L.verts
  window : L.Window v j m
  seq_eq : L'.seq = Function.update L.seq j ((L.seq j).set m v)

/-- A *proper* `v`-flip on side `b` (D7): `v ∈ cl L i b` and the middle `u₂` of the base
has a neighbour in `cl L i b \ {v}`. -/
def ProperFlip (i : Fin k) (b : Bool) (L L' : PL G P) (v : V) (j : Fin k) (m : ℕ) : Prop :=
  L.IsFlip L' v j m ∧ v ∈ L.cl i b ∧
    ∃ u₂, (L.seq j)[m]? = some u₂ ∧ ∃ w ∈ (L.cl i b).erase v, G.Adj u₂ w

/-- One `i`-adjacency step on side `b` (`cl i b`-adjacency) flipping in `v`.
Minimality of `L` and unresolvedness of `i` are built in (adjacency is only defined
from such `L`), so they propagate along chains. -/
def Step (i : Fin k) (b : Bool) (v : V) (L L' : PL G P) : Prop :=
  L.Minimal ∧ L.seq i = [] ∧ ∃ j m, ProperFlip i b L L' v j m

/-- `i`-relatedness (D7): reflexive–transitive closure of `i`-adjacency. -/
def Rel (i : Fin k) : PL G P → PL G P → Prop :=
  Relation.ReflTransGen (fun L L' => ∃ b v, Step i b v L L')

/-- Chains of steps all on side `b`. -/
def RelSide (i : Fin k) (b : Bool) : PL G P → PL G P → Prop :=
  Relation.ReflTransGen (fun L L' => ∃ v, Step i b v L L')

/-- `S̃_i(L₀)` (`b = true`) / `T̃_i(L₀)` (D8): union of `cl L i b` over `L` `i`-related
to `L₀`. -/
noncomputable def tl (L0 : PL G P) (i : Fin k) (b : Bool) : Finset V := by
  classical
  exact Finset.univ.filter (fun x => ∃ L, Rel i L0 L ∧ x ∈ L.cl i b)

/-! ## Relatedness modulo `W` and treacherous vertices (D10, D11) -/

/-- One step of adjacency modulo `W` (D11), the `T`-side being `!b0`: a proper flip
(on either side) with flip vertex `v ∉ W`, from `L` with `W ⊆ τ(L)`. -/
def StepMod (i : Fin k) (b0 : Bool) (W : Finset V) (L L' : PL G P) : Prop :=
  ∃ b v, Step i b v L L' ∧ v ∉ W ∧ W ⊆ L.cl i (!b0)

/-- Related modulo `W` (D11). -/
def RelMod (i : Fin k) (b0 : Bool) (W : Finset V) : PL G P → PL G P → Prop :=
  Relation.ReflTransGen (StepMod i b0 W)

/-- `u` is `L`-treacherous with unique `τ`-neighbour `v` (D10; `τ = cl · i (!b0)`):
`u = p_j[m]` is internal, `N(u) ∩ τ(L) = {v}`, and `v` is adjacent to `p_j[m-1]` and
`p_j[m+1]`. -/
def TreachVia (i : Fin k) (b0 : Bool) (L : PL G P) (u v : V) : Prop :=
  ∃ j m, 1 ≤ m ∧ m + 1 < (L.seq j).length ∧ (L.seq j)[m]? = some u ∧
    G.neighborFinset u ∩ L.cl i (!b0) = {v} ∧
    (∀ x, (L.seq j)[m - 1]? = some x → G.Adj v x) ∧
    (∀ x, (L.seq j)[m + 1]? = some x → G.Adj v x)

/-- `θ(L, v)`: the number of `L`-treacherous neighbours of `v` (D12). -/
noncomputable def theta (i : Fin k) (b0 : Bool) (L : PL G P) (v : V) : ℕ := by
  classical
  exact (Finset.univ.filter (fun u => TreachVia i b0 L u v)).card

/-! ### Basic membership lemmas -/

theorem mem_nbr {L : PL G P} {i : Fin k} {b : Bool} {x : V} :
    x ∈ L.nbr i b ↔ G.Adj (term P i b) x ∧ x ∉ L.verts := by
  simp [nbr]

theorem mem_cl {L : PL G P} {i : Fin k} {b : Bool} {x : V} :
    x ∈ L.cl i b ↔ x ∉ L.verts ∧ (x ∈ L.nbr i b ∨ ∃ y ∈ L.nbr i b, G.Adj x y) := by
  classical
  simp [cl]

theorem mem_tl {L0 : PL G P} {i : Fin k} {b : Bool} {x : V} :
    x ∈ L0.tl i b ↔ ∃ L, Rel i L0 L ∧ x ∈ L.cl i b := by
  classical
  simp [tl]

theorem mem_verts {L : PL G P} {x : V} :
    x ∈ L.verts ↔ x ∈ terminalFinset P ∨ ∃ j, x ∈ L.seq j := by
  simp [verts]

theorem terminalFinset_subset_verts (L : PL G P) : terminalFinset P ⊆ L.verts :=
  Finset.subset_union_left

theorem nbr_subset_cl (L : PL G P) (i : Fin k) (b : Bool) : L.nbr i b ⊆ L.cl i b := by
  intro x hx
  exact mem_cl.mpr ⟨(mem_nbr.mp hx).2, Or.inl hx⟩

theorem not_mem_verts_of_mem_cl {L : PL G P} {i : Fin k} {b : Bool} {x : V}
    (hx : x ∈ L.cl i b) : x ∉ L.verts :=
  (mem_cl.mp hx).1

theorem not_mem_terminal_of_mem_cl {L : PL G P} {i : Fin k} {b : Bool} {x : V}
    (hx : x ∈ L.cl i b) : x ∉ terminalFinset P :=
  fun h => not_mem_verts_of_mem_cl hx (L.terminalFinset_subset_verts h)

theorem not_mem_terminal_of_mem_tl {L0 : PL G P} {i : Fin k} {b : Bool} {x : V}
    (hx : x ∈ L0.tl i b) : x ∉ terminalFinset P := by
  obtain ⟨L, -, hL⟩ := mem_tl.mp hx
  exact not_mem_terminal_of_mem_cl hL

theorem cl_subset_tl (L0 : PL G P) (i : Fin k) (b : Bool) : L0.cl i b ⊆ L0.tl i b := by
  intro x hx
  exact mem_tl.mpr ⟨L0, Relation.ReflTransGen.refl, hx⟩

end PL

/-! ## The standing hypotheses -/

/-- The standing hypotheses of TW §4 for a graph `G` and a pairing `P`
(`s_j = P.start j`, `t_j = P.finish j`): `k ≥ 2`, the `2k` terminals are distinct,
`P` has no linkage, `δ(G) ≥ 5k` and `|V(G)| ≤ 10k`. -/
structure Setting (G : SimpleGraph V) [DecidableRel G.Adj] {k : ℕ}
    (P : IndexedPairs (Fin k) V) : Prop where
  hk : 2 ≤ k
  hP : P.DisjointTerminals
  hne : ∀ i, P.start i ≠ P.finish i
  hnot : ¬ Nonempty (IndexedLinkage G P)
  hdeg : ∀ x, 5 * k ≤ G.degree x
  hord : Fintype.card V ≤ 10 * k

/-- The core of the proof (TW §4 for `k ≥ 2`, `G` not `k`-linked): under `Setting`,
some induced subgraph on at least `2k` vertices is `k`-linked. `theorem16Strong_of_core`
derives `Theorem16Strong` from it. -/
def MainCore : Prop :=
  ∀ {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {k : ℕ} (P : IndexedPairs (Fin k) V), Setting G P →
    ∃ T : Finset V, 2 * k ≤ T.card ∧ KLinked (G.induce (T : Set V)) k

section Claims

variable (G : SimpleGraph V) [DecidableRel G.Adj] {k : ℕ} (P : IndexedPairs (Fin k) V)

open PL

/-! ## §3 Infrastructure claims -/

/-- **A1** (proved below as `claimA1`): a minimal partial linkage exists. -/
def ClaimA1 : Prop := ∃ L : PL G P, L.Minimal

/-- **A2**: if `P` has no linkage, every partial linkage has an unresolved index. -/
def ClaimA2 : Prop :=
  ¬ Nonempty (IndexedLinkage G P) → ∀ L : PL G P, ∃ i, L.seq i = []

/-- **A3** (blocks): blocks are pairwise disjoint, their union is `V(L)`, each has
`2..6` vertices, `|A ∩ V(L)| = Σ_j |A ∩ B_j|`, and `|V(L)| + |U(L)| = 2k + tot(L)`.
(Needs `hP`, `hne` from `Setting`.) -/
def ClaimA3 : Prop :=
  ∀ L : PL G P,
    (∀ j j', j ≠ j' → Disjoint (L.block j) (L.block j')) ∧
    L.verts = Finset.univ.biUnion L.block ∧
    (∀ j, 2 ≤ (L.block j).card ∧ (L.block j).card ≤ 6) ∧
    (∀ j, L.seq j ≠ [] → (L.block j).card = (L.seq j).length) ∧
    (∀ A : Finset V, (A ∩ L.verts).card = ∑ j, (A ∩ L.block j).card) ∧
    L.verts.card + L.used.card = 2 * k + L.totLen

/-- **A4** (replacement): replacing the lists at the indices in `J` by lists `q j`
satisfying `PathOK`, pairwise disjoint and disjoint from the untouched lists, gives a
partial linkage. -/
def ClaimA4 : Prop :=
  ∀ (L : PL G P) (J : Finset (Fin k)) (q : Fin k → List V),
    (∀ j ∈ J, PathOK G P j (q j)) →
    (∀ j ∈ J, ∀ j' ∈ J, j ≠ j' → ∀ x ∈ q j, x ∉ q j') →
    (∀ j ∈ J, ∀ j' ∉ J, ∀ x ∈ q j, x ∉ L.seq j') →
    ∃ L' : PL G P, L'.seq = fun j => if j ∈ J then q j else L.seq j

/-- **A5(iii)** (proved below as `claimA5`): a partial linkage with as many resolved
indices as a minimal one and no larger total length is minimal, of equal total length.
(A5(i),(ii) are immediate from `PL.Minimal`.) -/
def ClaimA5 : Prop :=
  ∀ L L' : PL G P, L.Minimal → L'.used.card = L.used.card → L'.totLen ≤ L.totLen →
    L'.Minimal ∧ L'.totLen = L.totLen

/-- **A6** (no short bypass): for minimal `L` and unresolved `j`, no `s_j`–`t_j` walk of
length `≤ 5` has all its vertices outside `V(L)` except its ends. -/
def ClaimA6 : Prop :=
  ∀ L : PL G P, L.Minimal → ∀ j, L.seq j = [] →
    ∀ w : G.Walk (P.start j) (P.finish j), w.length ≤ 5 →
      (∀ x ∈ w.support, x ∉ L.verts ∨ x = P.start j ∨ x = P.finish j) → False

/-- **A6.1–A6.3**: for minimal `L` and unresolved `j`: `s_j ≁ t_j`; `S_j ∩ T_j = ∅`;
every `v ∉ V(L)` is adjacent to at most one of `s_j, t_j`, i.e. `|N(v) ∩ B_j| ≤ 1`. -/
def ClaimA6cor : Prop :=
  ∀ L : PL G P, L.Minimal → ∀ j, L.seq j = [] →
    ¬ G.Adj (P.start j) (P.finish j) ∧
    Disjoint (L.nbr j true) (L.nbr j false) ∧
    ∀ v ∉ L.verts, (G.neighborFinset v ∩ L.block j).card ≤ 1

/-- **A7** (access walks): every `x ∈ cl L i b` is reached from `term i b` by a walk of
length `≤ 2` all of whose vertices other than `term i b` lie outside `V(L)`. -/
def ClaimA7 : Prop :=
  ∀ (L : PL G P) i b x, x ∈ L.cl i b →
    ∃ w : G.Walk (term P i b) x, w.length ≤ 2 ∧
      ∀ y ∈ w.support, y = term P i b ∨ y ∉ L.verts

/-- **F0, existence**: if `v ∉ V(L)` sees the window at `(j, m)`, the `v`-flip exists. -/
def ClaimF0exists : Prop :=
  ∀ (L : PL G P) v j m, v ∉ L.verts → L.Window v j m → ∃ L' : PL G P, L.IsFlip L' v j m

/-- **F0** (flip basics): a flip of a minimal `L` with `i` unresolved keeps `U`, `tot`;
`V(L') = V(L) - u₂ + v`; `L'` is minimal with `i` unresolved; `u₂ ∉ V(L')` and the
`u₂`-flip of `L'` at the same position is `L`. -/
def ClaimF0 : Prop :=
  ∀ (L L' : PL G P) v j m i u₂, L.Minimal → L.seq i = [] → L.IsFlip L' v j m →
    (L.seq j)[m]? = some u₂ →
    L'.used = L.used ∧ L'.totLen = L.totLen ∧ L'.verts = insert v (L.verts.erase u₂) ∧
    L'.Minimal ∧ L'.seq i = [] ∧ j ≠ i ∧ u₂ ∉ L'.verts ∧ u₂ ∉ terminalFinset P ∧
    L'.IsFlip L u₂ j m

/-- **F-comm** (two flips commute, list level). -/
def ClaimFcomm : Prop :=
  ∀ (L L₁ L₂ : PL G P) v₁ v₂ j₁ j₂ m₁ m₂,
    L.IsFlip L₁ v₁ j₁ m₁ → L₁.IsFlip L₂ v₂ j₂ m₂ →
    (∀ c, m₂ ≤ c + 1 → c ≤ m₂ + 1 → (L₁.seq j₂)[c]? ≠ some v₁) →
    (L.seq j₁)[m₁]? ≠ some v₂ →
    (j₁ = j₂ → m₁ + 2 ≤ m₂ ∨ m₂ + 2 ≤ m₁) ∧
    ∃ L₁' : PL G P, L.IsFlip L₁' v₂ j₂ m₂ ∧ L₁'.IsFlip L₂ v₁ j₁ m₁

/-! ## §4 Claims 4.2–4.5 -/

/-- **Claim 4.2(a)**: two neighbours of `v ∉ V(L)` on a path of a minimal `L` are at
distance `≤ 2` along it. -/
def Claim4_2a : Prop :=
  ∀ L : PL G P, L.Minimal → ∀ v ∉ L.verts, ∀ j a b x y, a < b →
    (L.seq j)[a]? = some x → (L.seq j)[b]? = some y → G.Adj v x → G.Adj v y → b ≤ a + 2

/-- **Claim 4.2(b)**: `v ∉ V(L)` has `≤ 3` neighbours on a path of a minimal `L`; if
exactly 3, they are the window at some internal position `m`. -/
def Claim4_2b : Prop :=
  ∀ L : PL G P, L.Minimal → ∀ v ∉ L.verts, ∀ j,
    (G.neighborFinset v ∩ (L.seq j).toFinset).card ≤ 3 ∧
    ((G.neighborFinset v ∩ (L.seq j).toFinset).card = 3 →
      ∃ m, L.Window v j m ∧
        ∀ x ∈ L.seq j, G.Adj v x →
          ∃ c, m ≤ c + 1 ∧ c ≤ m + 1 ∧ (L.seq j)[c]? = some x)

/-- **Claim 4.2(d)**: `v ∉ V(L)` has at most `3k - 2` neighbours in `V(L)`
(minimal `L` with an unresolved index). -/
def Claim4_2d : Prop :=
  ∀ L : PL G P, L.Minimal → (∃ i, L.seq i = []) → ∀ v ∉ L.verts,
    (G.neighborFinset v ∩ L.verts).card + 2 ≤ 3 * k

/-- **Claim 4.3.0** (per-block inequality, blueprint §4): with
`f_j = |N(s_i) ∩ B_j| + |N(t_i) ∩ B_j|` and `g_j = |N(v) ∩ B_j|`:
`f_i = 0`, `g_i ≤ 1`, and for `j ≠ i`: `f_j + g_j ≤ |B_j| + 5` and `f_j ≤ 8`. -/
def Claim4_3_0 : Prop :=
  ∀ L : PL G P, L.Minimal → ∀ i, L.seq i = [] → ∀ v ∉ L.verts,
    let f := fun j => (G.neighborFinset (P.start i) ∩ L.block j).card +
      (G.neighborFinset (P.finish i) ∩ L.block j).card
    let g := fun j => (G.neighborFinset v ∩ L.block j).card
    f i = 0 ∧ g i ≤ 1 ∧ ∀ j, j ≠ i → f j + g j ≤ (L.block j).card + 5 ∧ f j ≤ 8

/-- **Claim 4.3** (corrected, gap G1): `v ∉ V(L)` has at least six neighbours in
`S_i(L) ∪ T_i(L)` (TW: five). -/
def Claim4_3 : Prop :=
  ∀ L : PL G P, L.Minimal → ∀ i, L.seq i = [] → ∀ v ∉ L.verts,
    6 ≤ (G.neighborFinset v ∩ (L.nbr i true ∪ L.nbr i false)).card

/-- **Claim 4.3a** (gap G2): `|S_i(L)| + |T_i(L)| ≥ 2k + 8`. -/
def Claim4_3a : Prop :=
  ∀ L : PL G P, L.Minimal → ∀ i, L.seq i = [] →
    2 * k + 8 ≤ (L.nbr i true).card + (L.nbr i false).card

/-- **Claim 4.4(a–c)**: `S̄_i, T̄_i` are disjoint, non-adjacent, and partition
`V \ V(L)` (stated for both sides via `b`). -/
def Claim4_4 : Prop :=
  ∀ L : PL G P, L.Minimal → ∀ i, L.seq i = [] → ∀ b,
    Disjoint (L.cl i b) (L.cl i (!b)) ∧
    (∀ x ∈ L.cl i b, ∀ y ∈ L.cl i (!b), ¬ G.Adj x y) ∧
    L.cl i b ∪ L.cl i (!b) = Finset.univ \ L.verts

/-- **Claim 4.4(d)**: for `x ∈ cl L i b`, every neighbour of `x` outside `V(L)` lies in
`cl L i b`, and `x` has at least six neighbours in `nbr L i b`. -/
def Claim4_4d : Prop :=
  ∀ L : PL G P, L.Minimal → ∀ i, L.seq i = [] → ∀ b, ∀ x ∈ L.cl i b,
    (∀ y, G.Adj x y → y ∉ L.verts → y ∈ L.cl i b) ∧
    6 ≤ (G.neighborFinset x ∩ L.nbr i b).card

/-- **Claim 4.5**: a nonempty `S̄_i(L)` (or `T̄_i(L)`) has at least `2k + 3` vertices. -/
def Claim4_5 : Prop :=
  ∀ L : PL G P, L.Minimal → ∀ i, L.seq i = [] → ∀ b,
    (L.cl i b).Nonempty → 2 * k + 3 ≤ (L.cl i b).card

/-! ## §5 Flips and relatedness: Claims 4.6–4.9 -/

/-- **Claim 4.6(a,b)**: for a flip `L → L'` (flip vertex `v`, middle `u₂`) of a minimal
`L` with `i` unresolved, and either side `b`:
`cl L' i b \ {u₂} = cl L i b \ {v}`, and `u₂ ∈ cl L' i b` iff `u₂` has a neighbour in
`cl L i b \ {v}`. -/
def Claim4_6 : Prop :=
  ∀ (L L' : PL G P) v j m i b u₂, L.Minimal → L.seq i = [] → L.IsFlip L' v j m →
    (L.seq j)[m]? = some u₂ →
    (L'.cl i b).erase u₂ = (L.cl i b).erase v ∧
    (u₂ ∈ L'.cl i b ↔ ∃ w ∈ (L.cl i b).erase v, G.Adj u₂ w)

/-- **Corollary 4.6c** (exact update) for a flip with `v ∈ cl L i b`. -/
def Claim4_6c : Prop :=
  ∀ (L L' : PL G P) v j m i b u₂, L.Minimal → L.seq i = [] → L.IsFlip L' v j m →
    (L.seq j)[m]? = some u₂ → v ∈ L.cl i b →
    ((∃ w ∈ (L.cl i b).erase v, G.Adj u₂ w) →
      L'.cl i b = insert u₂ ((L.cl i b).erase v) ∧ L'.cl i (!b) = L.cl i (!b)) ∧
    ((¬ ∃ w ∈ (L.cl i b).erase v, G.Adj u₂ w) →
      L'.cl i b = (L.cl i b).erase v ∧ L'.cl i (!b) = insert u₂ (L.cl i (!b)))

/-- **Lemma F1** (properness is symmetric): if `L → L'` is a proper `v`-flip on side
`b` at `(j, m)` with middle `u₂`, then `L' → L` is a proper `u₂`-flip on side `b` at
`(j, m)`; in particular `Step` is symmetric. -/
def ClaimF1 : Prop :=
  ∀ (L L' : PL G P) i b v j m u₂, L.Minimal → L.seq i = [] →
    ProperFlip i b L L' v j m → (L.seq j)[m]? = some u₂ →
    L'.Minimal ∧ L'.seq i = [] ∧ ProperFlip i b L' L u₂ j m ∧ Step i b u₂ L' L

/-- `i`-relatedness is symmetric (from F1). -/
def ClaimRelSymm : Prop :=
  ∀ (i : Fin k) (L L' : PL G P), Rel i L L' → Rel i L' L

/-- Linkages related to a minimal `L₀` with `i` unresolved are minimal with `i`
unresolved (D7; from F0). -/
def ClaimRelInv : Prop :=
  ∀ (i : Fin k) (L0 L : PL G P), L0.Minimal → L0.seq i = [] → Rel i L0 L →
    L.Minimal ∧ L.seq i = []

/-- **Claim 4.7**: relatedness preserves `|S̄_i|` and `|T̄_i|`; a side-`b` step preserves
`cl · i (!b)` exactly. -/
def Claim4_7 : Prop :=
  (∀ (i : Fin k) (L L' : PL G P), Rel i L L' → ∀ b, (L'.cl i b).card = (L.cl i b).card) ∧
  (∀ (i : Fin k) b v (L L' : PL G P), Step i b v L L' → L'.cl i (!b) = L.cl i (!b))

/-- **Claim 4.8** (Gen(b), corrected, gap G3): a side-`b` step followed by a
side-`!b` step can be reordered. -/
def Claim4_8 : Prop :=
  ∀ (i : Fin k) b v₁ v₂ (L L₁ L₂ : PL G P), Step i b v₁ L L₁ → Step i (!b) v₂ L₁ L₂ →
    ∃ L₁', Step i (!b) v₂ L L₁' ∧ Step i b v₁ L₁' L₂

/-- **Lemma 4.8R** (reordering, gap G4): if `L'` is `i`-related to `L`, then there is `M`
with `L (side-!b steps)* M (side-b steps)* L'`; hence `cl M i b = cl L i b` and
`cl M i (!b) = cl L' i (!b)`. -/
def Claim4_8R : Prop :=
  ∀ (i : Fin k) b (L L' : PL G P), Rel i L L' →
    ∃ M, RelSide i (!b) L M ∧ RelSide i b M L' ∧
      M.cl i b = L.cl i b ∧ M.cl i (!b) = L'.cl i (!b)

/-- **Claim 4.9**: `S̃_i(L₀)` and `T̃_i(L₀)` are disjoint and non-adjacent. -/
def Claim4_9 : Prop :=
  ∀ (L0 : PL G P) i, L0.Minimal → L0.seq i = [] → ∀ b,
    Disjoint (L0.tl i b) (L0.tl i (!b)) ∧
    ∀ x ∈ L0.tl i b, ∀ y ∈ L0.tl i (!b), ¬ G.Adj x y

/-- **Lemma M1** (modulo bookkeeping): a step modulo `W` keeps `W ⊆ τ`, and its reverse
is again a step modulo `W`. -/
def ClaimM1 : Prop :=
  ∀ (i : Fin k) b0 (W : Finset V) (L L' : PL G P), StepMod i b0 W L L' →
    W ⊆ L'.cl i (!b0) ∧ StepMod i b0 W L' L

/-- **Lemma M2**: related modulo `W` implies related; it propagates `W ⊆ τ`; it is
monotone in `W`; it is symmetric. -/
def ClaimM2 : Prop :=
  ∀ (i : Fin k) b0 (W : Finset V) (L L' : PL G P), RelMod i b0 W L L' →
    Rel i L L' ∧ (W ⊆ L.cl i (!b0) → W ⊆ L'.cl i (!b0)) ∧
    (∀ W' ⊆ W, RelMod i b0 W' L L') ∧ RelMod i b0 W L' L

/-! ## §6 Claim 4.10 and the existence of an optimal linkage -/

/-- **Claim 4.10** (with gaps G5–G7 fixed; uses `EgawaKKY`): either some minimal `L`
with unresolved `j` has `S̄_j(L), T̄_j(L)` both nonempty, or for some side `c` the set
`T̃ = tl L₀ i c` has `≥ 2k` vertices and induces a `k`-linked graph. -/
def Claim4_10 : Prop :=
  ∀ (L0 : PL G P) i, L0.Minimal → L0.seq i = [] →
    (∃ (L : PL G P) (j : Fin k), L.Minimal ∧ L.seq j = [] ∧ (L.cl j true).Nonempty ∧
      (L.cl j false).Nonempty) ∨
    (∃ c, 2 * k ≤ (L0.tl i c).card ∧ KLinked (G.induce ((L0.tl i c : Finset V) : Set V)) k)

end Claims

/-! ## Optimal linkages (D9, corrected for gap G8) -/

/-- Data of Lemma O0: a minimal `L₀`, an unresolved index `i` (TW's `1`), the side
`b0` playing TW's `S` (so `σ = cl · i b0`, `τ = cl · i (!b0)`), with
`0 < |σ(L₀)| ≤ |τ(L₀)|` and (O3). "Optimal `L`" in Claims 4.11–4.16 means
`Rel O.i O.L0 L`. -/
structure Opt (G : SimpleGraph V) [DecidableRel G.Adj] {k : ℕ}
    (P : IndexedPairs (Fin k) V) where
  L0 : PL G P
  i : Fin k
  b0 : Bool
  minimal : L0.Minimal
  unres : L0.seq i = []
  pos : 0 < (L0.cl i b0).card
  le : (L0.cl i b0).card ≤ (L0.cl i (!b0)).card
  O3 : ∀ L' : PL G P, L'.Minimal → ∀ i', L'.seq i' = [] →
    min (L'.cl i' true).card (L'.cl i' false).card = 0 ∨
    (L0.cl i b0).card ≤ min (L'.cl i' true).card (L'.cl i' false).card

namespace Opt

variable {G : SimpleGraph V} [DecidableRel G.Adj] {k : ℕ} {P : IndexedPairs (Fin k) V}

/-- `σ(L)` (TW's `S̄₁(L)`). -/
noncomputable abbrev sig (O : Opt G P) (L : PL G P) : Finset V := L.cl O.i O.b0
/-- `τ(L)` (TW's `T̄₁(L)`). -/
noncomputable abbrev tau (O : Opt G P) (L : PL G P) : Finset V := L.cl O.i (!O.b0)
/-- `S̃` (TW's `S̃₁(L₀)`). -/
noncomputable abbrev St (O : Opt G P) : Finset V := O.L0.tl O.i O.b0
/-- `T̃` (TW's `T̃₁(L₀)`). -/
noncomputable abbrev Tt (O : Opt G P) : Finset V := O.L0.tl O.i (!O.b0)
/-- The class `𝓛` of linkages `i`-related to `L₀`. -/
abbrev InClass (O : Opt G P) (L : PL G P) : Prop := PL.Rel O.i O.L0 L
/-- `L`-treacherous with `τ`-neighbour `v`. -/
abbrev Treach (O : Opt G P) (L : PL G P) (u v : V) : Prop := PL.TreachVia O.i O.b0 L u v
/-- `θ(L, v)`. -/
noncomputable abbrev θ (O : Opt G P) (L : PL G P) (v : V) : ℕ := PL.theta O.i O.b0 L v
/-- Related modulo `W`. -/
abbrev RelMod (O : Opt G P) (W : Finset V) (L L' : PL G P) : Prop :=
  PL.RelMod O.i O.b0 W L L'

/-- `R̃` (D12) for given `L₂, v₁, v₂`: the union of `τ(L) \ {v₁, v₂}` over `L` related to
`L₂` modulo `{v₁, v₂}`. -/
noncomputable def Rt (O : Opt G P) (L2 : PL G P) (v1 v2 : V) : Finset V := by
  classical
  exact Finset.univ.filter (fun x => ∃ L, O.RelMod {v1, v2} L2 L ∧ x ∈ O.tau L ∧
    x ≠ v1 ∧ x ≠ v2)

theorem mem_Rt {O : Opt G P} {L2 : PL G P} {v1 v2 x : V} :
    x ∈ O.Rt L2 v1 v2 ↔
      ∃ L, O.RelMod {v1, v2} L2 L ∧ x ∈ O.tau L ∧ x ≠ v1 ∧ x ≠ v2 := by
  classical
  simp [Rt]

end Opt

/-- The first two choices of TW p. 321 (D12): `(L₁, v₁)` maximises `θ` over `L ∈ 𝓛`,
`v ∈ τ(L)`; `(L₂, v₂)` maximises `θ` over `L` related to `L₁` modulo `{v₁}`,
`v ∈ τ(L) \ {v₁}`. -/
structure Choice12 {G : SimpleGraph V} [DecidableRel G.Adj] {k : ℕ}
    {P : IndexedPairs (Fin k) V} (O : Opt G P) where
  L1 : PL G P
  v1 : V
  L2 : PL G P
  v2 : V
  rel1 : O.InClass L1
  mem1 : v1 ∈ O.tau L1
  max1 : ∀ L v, O.InClass L → v ∈ O.tau L → O.θ L v ≤ O.θ L1 v1
  rel2 : O.RelMod {v1} L1 L2
  mem2 : v2 ∈ O.tau L2
  ne12 : v2 ≠ v1
  max2 : ∀ L v, O.RelMod {v1} L1 L → v ∈ O.tau L → v ≠ v1 → O.θ L v ≤ O.θ L2 v2

namespace Choice12

variable {G : SimpleGraph V} [DecidableRel G.Adj] {k : ℕ} {P : IndexedPairs (Fin k) V}
  {O : Opt G P}

/-- `R̃` for these choices. -/
noncomputable abbrev Rt (C : Choice12 O) : Finset V := O.Rt C.L2 C.v1 C.v2

end Choice12

/-- All choices of TW p. 321 (D12): additionally `L₃` related to `L₂` modulo
`{v₁, v₂}` with `v₃ ∈ τ(L₃) \ {v₁, v₂}` of minimum degree in `G[R̃]`. -/
structure Choice {G : SimpleGraph V} [DecidableRel G.Adj] {k : ℕ}
    {P : IndexedPairs (Fin k) V} (O : Opt G P) extends Choice12 O where
  L3 : PL G P
  v3 : V
  rel3 : O.RelMod {v1, v2} L2 L3
  mem3 : v3 ∈ O.tau L3
  ne31 : v3 ≠ v1
  ne32 : v3 ≠ v2
  min3 : ∀ x ∈ toChoice12.Rt, degIn G toChoice12.Rt v3 ≤ degIn G toChoice12.Rt x

namespace Choice

variable {G : SimpleGraph V} [DecidableRel G.Adj] {k : ℕ} {P : IndexedPairs (Fin k) V}
  {O : Opt G P}

/-- `R̃`. -/
noncomputable abbrev Rt (C : Choice O) : Finset V := C.toChoice12.Rt

/-- `L_a` for `a = 0, 1, 2` (TW's `L₁, L₂, L₃`). -/
def Lof (C : Choice O) : Fin 3 → PL G P := ![C.L1, C.L2, C.L3]

/-- `v_a` for `a = 0, 1, 2` (TW's `v₁, v₂, v₃`). -/
def vof (C : Choice O) : Fin 3 → V := ![C.v1, C.v2, C.v3]

/-- `Z_a`: the `L_a`-treacherous neighbours of `v_a` not in `R̃`. -/
noncomputable def Z (C : Choice O) (a : Fin 3) : Finset V := by
  classical
  exact Finset.univ.filter (fun u => O.Treach (C.Lof a) u (C.vof a) ∧ u ∉ C.Rt)

/-- `ξ_a = |Z_a|`. -/
noncomputable def ξ (C : Choice O) (a : Fin 3) : ℕ := (C.Z a).card

end Choice

section OptClaims

variable {G : SimpleGraph V} [DecidableRel G.Adj] {k : ℕ} {P : IndexedPairs (Fin k) V}

/-- **Lemma O0** (TW p. 320; uses Claim 4.10, A1, A2): either some induced subgraph on
`≥ 2k` vertices is `k`-linked, or an `Opt` exists. -/
def ClaimO0 (G : SimpleGraph V) [DecidableRel G.Adj] (P : IndexedPairs (Fin k) V) : Prop :=
  (∃ T : Finset V, 2 * k ≤ T.card ∧ KLinked (G.induce (T : Set V)) k) ∨ Nonempty (Opt G P)

/-- **D9 class facts** (gap G8; from `ClaimRelInv`, 4.5, 4.7): every `L ∈ 𝓛` is minimal
with `i` unresolved, `|σ(L)| = |σ(L₀)|`, `|τ(L)| = |τ(L₀)|`, and `2k + 3 ≤ |σ(L₀)|`. -/
def ClaimD9 (O : Opt G P) : Prop :=
  (2 * k + 3 ≤ (O.sig O.L0).card) ∧
  ∀ L, O.InClass L → L.Minimal ∧ L.seq O.i = [] ∧
    (O.sig L).card = (O.sig O.L0).card ∧ (O.tau L).card = (O.tau O.L0).card

/-! ## §7 Claims 4.11, 4.12 -/

/-- **Claim 4.11**: for `L ∈ 𝓛` and `v ∈ σ(L)`, every `v`-flip of `L` is proper. -/
def Claim4_11 (O : Opt G P) : Prop :=
  ∀ L, O.InClass L → ∀ v ∈ O.sig L, ∀ (L' : PL G P) j m, L.IsFlip L' v j m →
    PL.ProperFlip O.i O.b0 L L' v j m

/-- **Claim 4.12** (uses `EgawaKKY`): `|S̃| ≥ 4k`, or `|S̃| ≥ 3k + 2` and `G[S̃]` is
`k`-linked. -/
def Claim4_12 (O : Opt G P) : Prop :=
  4 * k ≤ O.St.card ∨
    (3 * k + 2 ≤ O.St.card ∧ KLinked (G.induce ((O.St : Finset V) : Set V)) k)

/-! ## §8 Treacherous vertices and `R̃`: Claims 4.13–4.20 -/

/-- **Remark T0**: for `L ∈ 𝓛`, `v ∈ τ(L)` and a `v`-flip at `(j, m)` with middle `u`,
the flip is not proper iff `u` is `L`-treacherous with `τ`-neighbour `v`. -/
def ClaimT0 (O : Opt G P) : Prop :=
  ∀ L, O.InClass L → ∀ v ∈ O.tau L, ∀ (L' : PL G P) j m u, L.IsFlip L' v j m →
    (L.seq j)[m]? = some u →
    ((¬ ∃ w ∈ (O.tau L).erase v, G.Adj u w) ↔ O.Treach L u v)

open scoped Classical in
/-- **Remark T1**: for `L ∈ 𝓛`, two treacherous vertices are never consecutive on a path,
and there are at most `2(k - 1)` treacherous vertices in total. -/
def ClaimT1 (O : Opt G P) : Prop :=
  ∀ L, O.InClass L →
    (∀ j m u u' v v', (L.seq j)[m]? = some u → (L.seq j)[m + 1]? = some u' →
      O.Treach L u v → O.Treach L u' v' → False) ∧
    (Finset.univ.filter (fun u => ∃ v, O.Treach L u v)).card ≤ 2 * (k - 1)

/-- **Claim 4.15** (strengthened, gap G10): for `L ∈ 𝓛`, `u = p_j[m]` treacherous with
`τ`-neighbour `v`, and a `w`-flip of `L` at `(j', m')` with `w ∉ V(L)`, `w ≠ v`:
`(j', m') ∉ {(j, m-1), (j, m), (j, m+1)}` (so `u` is not in its base and positions
`m-1, m, m+1` of `p_j` are unchanged). -/
def Claim4_15 (O : Opt G P) : Prop :=
  ∀ L, O.InClass L → ∀ v u j m, (L.seq j)[m]? = some u → O.Treach L u v →
    ∀ w, w ∉ L.verts → w ≠ v → ∀ (L' : PL G P) j' m', L.IsFlip L' w j' m' →
      ¬ (j' = j ∧ m ≤ m' + 1 ∧ m' ≤ m + 1)

/-- **Claim 4.16**: for `L ∈ 𝓛`, `u` treacherous with `τ`-neighbour `v`, and `L'`
related to `L` modulo `{v}`: `v ∈ τ(L')` and `u` is `L'`-treacherous with
`τ`-neighbour `v`. -/
def Claim4_16 (O : Opt G P) : Prop :=
  ∀ L, O.InClass L → ∀ v ∈ O.tau L, ∀ u, O.Treach L u v →
    ∀ L', O.RelMod {v} L L' → v ∈ O.tau L' ∧ O.Treach L' u v

/-- Existence of the first two choices (D12; maxima of bounded nonempty sets). -/
def ClaimChoice12 (O : Opt G P) : Prop := Nonempty (Choice12 O)

open scoped Classical in
/-- **Claim 4.13**: for `L` related to `L₂` modulo `{v₁, v₂}` and `v ∈ R̃ \ V(L)`, with
`ξ` the number of `L`-treacherous neighbours of `v` outside `R̃`:
`deg_{R̃}(v) ≥ 3k - ξ - 1`. -/
def Claim4_13 {O : Opt G P} (C : Choice12 O) : Prop :=
  ∀ L, O.RelMod {C.v1, C.v2} C.L2 L → ∀ v ∈ C.Rt, v ∉ L.verts →
    3 * k ≤ degIn G C.Rt v +
      (Finset.univ.filter (fun u => O.Treach L u v ∧ u ∉ C.Rt)).card + 1

/-- **D12 derived facts, first part** (blueprint §8, after Lemma M2; from M2, 4.9 is not
needed): `L₁, L₂ ∈ 𝓛`, `v₁ ∈ τ(L₂)`; every `L` related to `L₂` modulo `{v₁, v₂}` is in
`𝓛` with `v₁, v₂ ∈ τ(L)`; `R̃ ⊆ T̃`, `v₁, v₂ ∈ T̃ \ R̃`. -/
def ClaimD12a {O : Opt G P} (C : Choice12 O) : Prop :=
  O.InClass C.L1 ∧ O.InClass C.L2 ∧ C.v1 ∈ O.tau C.L2 ∧
  (∀ L, O.RelMod {C.v1, C.v2} C.L2 L → O.InClass L ∧ C.v1 ∈ O.tau L ∧ C.v2 ∈ O.tau L) ∧
  C.Rt ⊆ O.Tt ∧ C.v1 ∈ O.Tt ∧ C.v2 ∈ O.Tt ∧ C.v1 ∉ C.Rt ∧ C.v2 ∉ C.Rt

/-- **Claim 4.14** (gap G9 fixed): `|R̃| ≥ 3k`. -/
def Claim4_14 {O : Opt G P} (C : Choice12 O) : Prop := 3 * k ≤ C.Rt.card

/-- Existence of all choices (D12; uses 4.14 for `R̃ ≠ ∅`). -/
def ClaimChoice (O : Opt G P) : Prop := Nonempty (Choice O)

/-- **D12 derived facts, second part** (from M2): `L₃ ∈ 𝓛`, `v₃ ∈ R̃`, `L₃` is related to
`L₁` modulo `{v₁}` and to `L₂` modulo `{v₂}`, and `v₃ ∈ τ(L₃)`. -/
def ClaimD12b {O : Opt G P} (C : Choice O) : Prop :=
  O.InClass C.L3 ∧ C.v3 ∈ C.Rt ∧ O.RelMod {C.v1} C.L1 C.L3 ∧ O.RelMod {C.v2} C.L2 C.L3

/-- **Claim 4.17** (gap G12): an `L_a`-treacherous neighbour `u` of `v_a` is not adjacent
to `v_c` for `c > a`, and `u ∉ S̃`. -/
def Claim4_17 {O : Opt G P} (C : Choice O) : Prop :=
  ∀ a : Fin 3, ∀ u, O.Treach (C.Lof a) u (C.vof a) →
    (∀ c : Fin 3, a < c → ¬ G.Adj u (C.vof c)) ∧ u ∉ O.St

/-- **Claim 4.18**: for `a ∈ {1, 2}` (indices `0, 1`), no `L_a`-treacherous neighbour of
`v_a` lies in `R̃`. -/
def Claim4_18 {O : Opt G P} (C : Choice O) : Prop :=
  ∀ a : Fin 3, a.val < 2 → ∀ u, O.Treach (C.Lof a) u (C.vof a) → u ∉ C.Rt

/-- **Claim 4.19**: `ξ₁ ≥ ξ₂ ≥ ξ₃`. -/
def Claim4_19 {O : Opt G P} (C : Choice O) : Prop :=
  C.ξ 1 ≤ C.ξ 0 ∧ C.ξ 2 ≤ C.ξ 1

/-- **Claim 4.20** (uses `EgawaKKY`): if `|R̃| < 4k` then `|R̃| + 3ξ₃ ≥ 4k + 3` or
`G[R̃]` is `k`-linked. -/
def Claim4_20 {O : Opt G P} (C : Choice O) : Prop :=
  C.Rt.card < 4 * k →
    4 * k + 3 ≤ C.Rt.card + 3 * C.ξ 2 ∨ KLinked (G.induce ((C.Rt : Finset V) : Set V)) k

/-- **Final count** (§9; from 4.9, 4.12, 4.17, 4.19, 4.20 and `Setting`): some induced
subgraph on `≥ 2k` vertices is `k`-linked. -/
def ClaimFinal {O : Opt G P} (_C : Choice O) : Prop :=
  ∃ T : Finset V, 2 * k ≤ T.card ∧ KLinked (G.induce (T : Set V)) k

end OptClaims

/-! ## Proved structural lemmas -/

section Proved

variable {G : SimpleGraph V} [DecidableRel G.Adj] {k : ℕ} {P : IndexedPairs (Fin k) V}

theorem PL.used_card_le (L : PL G P) : L.used.card ≤ k := by
  unfold PL.used
  exact (Finset.card_filter_le _ _).trans (by simp)

/-- **A1**: a minimal partial linkage exists. -/
theorem claimA1 : ClaimA1 G P := by
  classical
  -- maximal number of resolved indices
  have hex : ∃ n, ∃ L : PL G P, L.used.card = n := ⟨_, PL.empty G P, rfl⟩
  let N := Nat.findGreatest (fun n => ∃ L : PL G P, L.used.card = n) k
  have hN : ∃ L : PL G P, L.used.card = N := by
    obtain ⟨L, hL⟩ : ∃ L : PL G P, L.used.card = (PL.empty G P).used.card := ⟨_, rfl⟩
    refine Nat.findGreatest_spec (P := fun n => ∃ L : PL G P, L.used.card = n)
      (m := (PL.empty G P).used.card) (PL.used_card_le _) ⟨_, rfl⟩
  have hNmax : ∀ L : PL G P, L.used.card ≤ N := fun L =>
    Nat.le_findGreatest (PL.used_card_le L) ⟨L, rfl⟩
  -- minimal total length among those
  have htex : ∃ t, ∃ L : PL G P, L.used.card = N ∧ L.totLen = t := by
    obtain ⟨L, hL⟩ := hN
    exact ⟨_, L, hL, rfl⟩
  obtain ⟨L, hLN, hLt⟩ := Nat.find_spec htex
  refine ⟨L, fun L' => ⟨hLN ▸ hNmax L', fun h => ?_⟩⟩
  rw [hLt]
  exact Nat.find_min' htex ⟨L', h.trans hLN, rfl⟩

/-- **A5(iii)**. -/
theorem claimA5 : ClaimA5 G P := by
  intro L L' hL hU ht
  have hle : L.totLen ≤ L'.totLen := (hL L').2 hU
  refine ⟨fun L'' => ?_, le_antisymm ht hle⟩
  obtain ⟨h1, h2⟩ := hL L''
  refine ⟨hU ▸ h1, fun h => ?_⟩
  have := h2 (h.trans hU)
  omega

/-- A5(i),(ii) in usable form. -/
theorem PL.Minimal.used_card_le {L : PL G P} (hL : L.Minimal) (L' : PL G P) :
    L'.used.card ≤ L.used.card := (hL L').1

theorem PL.Minimal.totLen_le {L : PL G P} (hL : L.Minimal) {L' : PL G P}
    (h : L'.used.card = L.used.card) : L.totLen ≤ L'.totLen := (hL L').2 h

/-- A resolved list as a path of `G` (bridge to Norin–Steiner's `IndexedLinkage`). -/
def PL.toPath (L : PL G P) (j : Fin k) (hne : L.seq j ≠ []) :
    G.Path (P.start j) (P.finish j) :=
  ⟨(SimpleGraph.Walk.ofSupport _ hne (L.ok j).chain).copy
      (Option.some_inj.mp (((L.ok j).head hne).symm.trans (List.head?_eq_some_head hne)).symm)
      (Option.some_inj.mp (((L.ok j).last hne).symm.trans
        (List.getLast?_eq_some_getLast hne)).symm),
    by
      rw [SimpleGraph.Walk.isPath_def, SimpleGraph.Walk.support_copy,
        SimpleGraph.Walk.support_ofSupport]
      exact (L.ok j).nodup⟩

@[simp] theorem PL.support_toPath (L : PL G P) (j : Fin k) (hne : L.seq j ≠ []) :
    (L.toPath j hne).val.support = L.seq j := by
  simp [PL.toPath]

/-- **A2**: if `P` has no linkage, every partial linkage has an unresolved index. -/
theorem claimA2 : ClaimA2 G P := by
  intro hnot L
  by_contra hall
  push Not at hall
  apply hnot
  refine ⟨⟨fun j => L.toPath j (hall j), ?_⟩⟩
  intro i j hij
  rw [Set.disjoint_left]
  intro x hxi hxj
  have hxi' : x ∈ (L.toPath i (hall i)).val.support := hxi
  have hxj' : x ∈ (L.toPath j (hall j)).val.support := hxj
  rw [PL.support_toPath] at hxi' hxj'
  exact L.disj i j hij x hxi' hxj'

end Proved

/-- **R0** (abstract reordering; blueprint §3): if `A ; B ⊆ B ; A` then
`(A ∪ B)* ⊆ B* ; A*`. -/
theorem claimR0 {α : Type*} (A B : α → α → Prop)
    (hcomm : ∀ x y z, A x y → B y z → ∃ w, B x w ∧ A w z) :
    ∀ x y, Relation.ReflTransGen (fun a b => A a b ∨ B a b) x y →
      ∃ w, Relation.ReflTransGen B x w ∧ Relation.ReflTransGen A w y := by
  -- (i) A ; B* ⊆ B* ; A
  have h1 : ∀ x y z, A x y → Relation.ReflTransGen B y z →
      ∃ w, Relation.ReflTransGen B x w ∧ A w z := by
    intro x y z hxy hyz
    induction hyz with
    | refl => exact ⟨x, Relation.ReflTransGen.refl, hxy⟩
    | tail _ hbc ih =>
      obtain ⟨w, hxw, hwb⟩ := ih
      obtain ⟨w', hww', hw'c⟩ := hcomm _ _ _ hwb hbc
      exact ⟨w', hxw.tail hww', hw'c⟩
  -- (ii) A* ; B* ⊆ B* ; A*
  have h2 : ∀ x y z, Relation.ReflTransGen A x y → Relation.ReflTransGen B y z →
      ∃ w, Relation.ReflTransGen B x w ∧ Relation.ReflTransGen A w z := by
    intro x y z hxy hyz
    induction hxy using Relation.ReflTransGen.head_induction_on generalizing z with
    | refl => exact ⟨z, hyz, Relation.ReflTransGen.refl⟩
    | head hab _ ih =>
      obtain ⟨w, hcw, hwz⟩ := ih z hyz
      obtain ⟨w', haw', hw'w⟩ := h1 _ _ _ hab hcw
      exact ⟨w', haw', Relation.ReflTransGen.head hw'w hwz⟩
  -- (iii)
  intro x y hxy
  induction hxy with
  | refl => exact ⟨x, Relation.ReflTransGen.refl, Relation.ReflTransGen.refl⟩
  | tail _ hbc ih =>
    obtain ⟨w, hxw, hwb⟩ := ih
    rcases hbc with hA | hB
    · exact ⟨w, hxw, hwb.tail hA⟩
    · obtain ⟨w', hww', hw'c⟩ := h2 _ _ _ hwb (Relation.ReflTransGen.single hB)
      exact ⟨w', hxw.trans hww', hw'c⟩

/-! ## Trivial cases, induced degrees, and top-level reductions -/

section TopLevel

/-- `KLinked _ 0` holds trivially. -/
theorem kLinked_zero {W : Type*} [Fintype W] [DecidableEq W] (H : SimpleGraph W) :
    KLinked H 0 := by
  intro P _ _
  exact ⟨⟨fun i => i.elim0, fun i => i.elim0⟩⟩

/-- A preconnected graph is `1`-linked. -/
theorem kLinked_one_of_preconnected {W : Type*} [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) (h : H.Preconnected) : KLinked H 1 := by
  intro P _ _
  refine ⟨⟨fun i => (h (P.start i) (P.finish i)).some.toPath, ?_⟩⟩
  intro i j hij
  exact absurd (Subsingleton.elim i j) hij

/-- **Case `k = 1`** (gap G13): a graph of minimum degree `≥ 5` on a nonempty vertex set
has a `1`-linked induced subgraph on `≥ 2` vertices (a connected component). -/
theorem exists_kLinked_one {V : Type u} [Fintype V] [Nonempty V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hdeg : ∀ x, 5 ≤ G.degree x) :
    ∃ T : Finset V, 2 ≤ T.card ∧ KLinked (G.induce (T : Set V)) 1 := by
  classical
  obtain ⟨x⟩ := ‹Nonempty V›
  let C := G.connectedComponentMk x
  let T : Finset V := Finset.univ.filter (fun y => y ∈ C.supp)
  have hT : (T : Set V) = C.supp := by
    ext y
    simp [T]
  refine ⟨T, ?_, ?_⟩
  · have hpos : 0 < G.degree x := by have := hdeg x; omega
    obtain ⟨y, hy⟩ := (G.degree_pos_iff_exists_adj x).mp hpos
    have hxT : x ∈ T := by simp [T, C]
    have hyT : y ∈ T := by
      simp only [T, Finset.mem_filter, Finset.mem_univ, true_and,
        SimpleGraph.ConnectedComponent.mem_supp_iff, C]
      exact (SimpleGraph.ConnectedComponent.eq.mpr hy.reachable).symm
    exact Finset.one_lt_card.mpr ⟨x, hxT, y, hyT, hy.ne⟩
  · apply kLinked_one_of_preconnected
    have hconn : (G.induce C.supp).Connected :=
      (SimpleGraph.ConnectedComponent.maximal_connected_induce_supp C).prop
    rw [hT]
    exact hconn.preconnected

/-- Degree in an induced subgraph is `degIn`. -/
theorem degree_induce_eq_degIn {V : Type u} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (A : Finset V)
    [DecidableRel (G.induce (A : Set V)).Adj] (v : (A : Set V)) :
    (G.induce (A : Set V)).degree v = degIn G A v := by
  classical
  unfold degIn
  rw [← SimpleGraph.card_neighborFinset_eq_degree,
    ← Finset.card_map (Function.Embedding.subtype _)]
  congr 1
  ext y
  simp only [Finset.mem_map, SimpleGraph.mem_neighborFinset, Function.Embedding.coe_subtype,
    Finset.mem_inter]
  constructor
  · rintro ⟨w, hw, rfl⟩
    exact ⟨by simpa using hw, w.2⟩
  · rintro ⟨hy, hyA⟩
    exact ⟨⟨y, hyA⟩, by simpa using hy, rfl⟩

/-- `EgawaKKY` applied to an induced subgraph `G[A]`, with degrees measured by `degIn`.
This is the form used in Claims 4.10, 4.12 and 4.20. -/
theorem kLinked_induce_of_egawaKKY (h41 : EgawaKKY.{u}) {V : Type u} [Fintype V]
    [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (A : Finset V) (k δ : ℕ)
    (hk : 2 ≤ k) (hA : 3 * k ≤ A.card) (hδ : ∀ v ∈ A, δ ≤ degIn G A v)
    (h4 : 4 * k ≤ A.card → A.card + 2 * k ≤ 2 * δ + 3)
    (h5 : A.card < 4 * k → A.card + 5 * k ≤ 3 * δ + 5) :
    KLinked (G.induce (A : Set V)) k := by
  classical
  have hcard : Fintype.card (A : Set V) = A.card := by simp
  refine h41 (A : Set V) (G.induce (A : Set V)) k δ hk (hcard ▸ hA) ?_ (hcard ▸ h4)
    (hcard ▸ h5)
  intro x
  rw [degree_induce_eq_degIn]
  exact hδ x x.2

/-- `Theorem16Strong` implies `Theorem16`. -/
theorem theorem16_of_strong (h : Theorem16Strong.{u}) : Theorem16.{u} := by
  intro V _ _ _ G _ k hdeg hord
  obtain ⟨T, h2k, hT10, hlink⟩ := h G k hdeg hord
  refine ⟨T, ?_, hT10, hlink⟩
  have hk : 1 ≤ k := by
    have := Fintype.card_pos (α := V)
    omega
  exact Finset.card_pos.mp (by omega)

/-- `Theorem16Strong` follows from the core statement `MainCore` (the case `k ≥ 2`,
`G` not `k`-linked): `k = 0` is vacuous, `k = 1` is `exists_kLinked_one`, and a
`k`-linked `G` gives `T = V`. -/
theorem theorem16Strong_of_core (h : MainCore.{u}) : Theorem16Strong.{u} := by
  intro V _ _ _ G _ k hdeg hord
  classical
  obtain ⟨x⟩ := ‹Nonempty V›
  have hcardV : 5 * k + 1 ≤ Fintype.card V := by
    have := G.degree_lt_card_verts x
    have := hdeg x
    omega
  rcases Nat.lt_or_ge k 2 with hk | hk
  · interval_cases k
    · omega
    · obtain ⟨T, hT2, hlink⟩ := exists_kLinked_one G (by simpa using hdeg)
      exact ⟨T, by simpa using hT2, (Finset.card_le_univ T).trans hord, hlink⟩
  · by_cases hG : KLinked G k
    · refine ⟨Finset.univ, ?_, ?_, ?_⟩
      · rw [Finset.card_univ]; omega
      · simpa using hord
      · have hset : ((Finset.univ : Finset V) : Set V) = Set.univ := by
          ext y
          simp
        rw [hset]
        exact kLinked_of_iso (G.induceUnivIso).symm k hG
    · unfold KLinked at hG
      push Not at hG
      obtain ⟨P, hP, hne, hfailed⟩ := hG
      have hnotL : ¬ Nonempty (IndexedLinkage G P) := by
        rintro ⟨L⟩
        exact hfailed.false L
      obtain ⟨T, hT, hlink⟩ := h G P ⟨hk, hP, hne, hnotL, hdeg, hord⟩
      exact ⟨T, hT, (Finset.card_le_univ T).trans hord, hlink⟩

/-- **Top-level assembly** (Group A): `MainCore` follows from Lemma O0, the existence of
the choices, and the final count. -/
theorem mainCore_of_claims
    (hO0 : ∀ {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
      {k : ℕ} (P : IndexedPairs (Fin k) V), Setting G P → ClaimO0 G P)
    (hChoice : ∀ {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
      [DecidableRel G.Adj] {k : ℕ} (P : IndexedPairs (Fin k) V), Setting G P →
      ∀ O : Opt G P, ClaimChoice O)
    (hFinal : ∀ {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
      [DecidableRel G.Adj] {k : ℕ} (P : IndexedPairs (Fin k) V), Setting G P →
      ∀ (O : Opt G P) (C : Choice O), ClaimFinal C) :
    MainCore.{u} := by
  intro V _ _ G _ k P hS
  rcases hO0 G P hS with hT | hO
  · exact hT
  · obtain ⟨O⟩ := hO
    obtain ⟨C⟩ := hChoice G P hS O
    exact hFinal G P hS O C

end TopLevel

end TW16
end HadwigerConstant
