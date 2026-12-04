# Lean formalisation of Theorem 1 (constant 4.5)

Lean 4 + Mathlib formalisation of Theorem 1 of D. R. Wood, *An explicit bound on the extremal
function for complete minors* (`complete_minors/kt_minor.tex`):

> For every integer `t ≥ 2`, every graph `G` with `d(G) ≥ 4.5 t √(log t)` has a `K_t` minor.

```lean
theorem KtMinor45.kt_minor_45 : ∀ (t : ℕ), 2 ≤ t → ∀ (V : Type u) [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj], 1 ≤ Fintype.card V →
    (4.5 : ℝ) * t * √(Real.log t) * Fintype.card V ≤ G.edgeFinset.card → HasKMinor G t
```

`HasKMinor G t` says that `G` has a model of `K_t` (pairwise disjoint non-empty connected branch
sets, pairwise joined by edges), as in Section 1 of the paper.

## Building

Lean `v4.32.1`, Mathlib `v4.32.1`. `lake exe cache get`, then `LEAN_NUM_THREADS=5 lake build`
(about 15 minutes wall clock on a 10-core laptop with 16 GB; the data files use up to 2 GB each, so
limit the number of threads on smaller machines). `lake env lean KtMinor45/AxCheck.lean` prints

```
'KtMinor45.kt_minor_45' depends on axioms: [propext, Classical.choice, Quot.sound]
```

No `sorry`, no `axiom`, no `native_decide`. All computations are checked by the kernel
(`decide +kernel`).

## Files and the paper

| File | Contents |
|---|---|
| `Basic`, `Ops` | models, minors, Lemma 2 (`lemma_apex`), deletion/contraction counts, minimal minors |
| `Red1` | density, Lemma 3 (`lemma_red1`) |
| `Red2` | `N`, density functions (condition (1)), `V(n)`, `D(n)`, Lemma 4 (`lemma_red2`) |
| `Dense` | Lemma 5, `ℓ_k(π)` (`ellR`), Lemma 6 (`lemma_connect`) |
| `Sample`, `CoreDefs`, `Core` | `S_j`, `π_i`, `w_a`, `ψ`, condition (2), (3)–(5), Lemma 7 (`lemma_core`, charged costs) |
| `Assembly` | admissible sequences, certified pairs, Lemma 8 (`lemma_assembly`) |
| `CertMono`, `Check9`, `Runs`, `Small9`, `Data9/*`, `Lemma9` | Lemma 9 (`lemma_small`, `4 ≤ t ≤ 400`) |
| `Slopes` | slope data, `v_j`, `V_j`, `R̃_j`, Lemma 10 (`lemma_slopes`) |
| `Threshold` | threshold data, `A_p`, `𝒩`, threshold sequences, Lemma 11 (`lemma_threshold`) |
| `Check12`, `Thr12`, `Middle12`, `Data12/*`, `Lemma12` | cells, Lemma 12 (`lemma_middle`, `401 ≤ t ≤ 10^35`) |
| `Canonical`, `CanonA`, `CanonN`, `Riemann13`, `Numbers13`, `Large13` | canonical threshold data, (H1)–(H6), Lemma 13 (`lemma_large`) |
| `Integral`, `LogBounds` | sums bounded by integrals; rational bounds for logarithms |
| `Small`, `Theorem` | `t = 2, 3`; Theorem 1 (`theorem_Kt`, `kt_minor_45`) |

## Correspondence with the paper

Every lemma of the paper used in the proof of Theorem 1 has a Lean counterpart with the same
hypotheses and conclusion. Differences in the computer checks (the statements are unchanged):

* **Lemma 9.** Checking condition (2) position by position for every value of `V` (as
  `exact_recheck.py` does) would take about 5 CPU hours in the kernel. Instead, each certificate is a
  sequence given by runs `(k, n, L)` with charged cost `L` (Lemma 7 allows charged costs); the
  inequality `L ≥ ℓ_k(π)` and condition (2) are checked at the last position of each run, with the sums
  over runs bounded by an integral, in fixed point (`2^-256`, rounded up). Certified pairs are monotone
  (smaller `V`, larger `D`) and preserved under `(V, D) ↦ (V + δ, D + δ)` for `δ ≥ 0` (`CertMono.lean`), so about
  `3t` certificates per `t` suffice. The density function `Φ` is given by its increments, computed by
  the greedy rule of `exact_recheck.py` with `D̄(V)` replaced by the least `D` covered by a certificate
  (with a fallback to `Φ(n) > C(n,2)`). It may differ from the script's `Φ`, but it gives the same `f` as
  the paper for all 397 values of `t`. The certificates come from the paper's floating-point search
  (`scripts/gen9.py`, `scripts/emit9.py`); the scripts are not trusted.
* **Lemma 12.** The 728 cells of `tail_cells_45.txt` are checked as in `tail_cells.py`: `A_p` and
  `𝒩` exactly in `Rat`, logarithms with rational bounds (precision `2^-200`) instead of 200-bit
  interval arithmetic (`scripts/gen12.py`). The integers `V_j^+` are read from the file and checked
  (`V_j ≤ V_j^+`), not recomputed.
* **Lemma 13.** `Π_k` is written as `exp((log(k²-k-1) - Λ_h)/(k²-1))`; (H6) is used in the equivalent
  form with `2^{-(k*+1)(k*-1/2)} = (1/√2)^{k*+1} 2^{-(k*-1)(k*+1)}`; the numerical facts use rational
  constants `α_j`, `p_j^±` (6 decimals) and lower bounds for `Γ_j` from 1000-step Riemann sums,
  checked by the kernel (`scripts/riem13.py` computes the lower bounds for `Γ_j`). The enclosures of
  `r_j/c`, `Y_j/c`, `v_j/c`, `h/c` and `π_lo` use only `c ≥ 10^16`, with slack `10^-15`, instead of the
  interval arithmetic over `u ∈ [0, u_max]` of `tail_hand.py`.

The generators in `scripts/` read the paper's ancillary scripts and `tail_cells_45.txt` from the directory two levels up, which holds the other ancillary files of the paper. `scripts/gen9.py` writes its intermediate certificates to `scripts/data9/`, which is not included.
