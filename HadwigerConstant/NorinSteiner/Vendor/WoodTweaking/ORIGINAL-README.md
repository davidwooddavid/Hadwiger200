# Lean formalisation

Our Lean files build on the Lean 4 + Mathlib formalisation of Norin and Steiner,
https://github.com/snorin239/LinearHadwiger (commit 9ef0db5, Lean/Mathlib v4.32.1).

Setup (the build directory needs about 9 GB):

    git clone https://github.com/snorin239/LinearHadwiger.git NorinSteinerLean
    cd NorinSteinerLean
    git checkout 9ef0db5
    cp -r <this folder>/HadwigerConstant .
    printf '\n[[lean_lib]]\nname = "HadwigerConstant"\nglobs = ["HadwigerConstant.+"]\n' >> lakefile.toml
    lake exe cache get && lake build HadwigerConstant
    lake env lean HadwigerConstant/AxCheck.lean

Numbering. This README uses the numbering of the current paper. The Lean file names, docstrings
and comments use the numbering of the paper before its sections were reordered; call this the *old numbering*. `DoubleFanTwo.lean` uses the current numbering. `Skeleton.lean`, `Mader.lean`, `Hub.lean` and the
supplementary files listed below use section numbers one higher than the old numbering (for example,
Lemma 10.9 there is Lemma 9.9 in the old numbering). The paper was reordered as follows: old
Sections 4, 5 and 6 are now Sections 6, 7 and 4; old Section 7 was removed (its proof is now in the
proof of Lemma 5.4); old Subsections 9.1–9.3 are now Section 5; old Subsections 9.4–9.5 are now
Section 9; old Lemma 5.5 is now Lemma 3.17 and old Theorem 5.3 is now Theorem 3.12. The following table lists every result of the
paper that the Lean files mention.

| Old numbering | Numbering in `Skeleton`, `Mader`, `Hub` and supplementary files | Current paper |
|---|---|---|
| Lemma 3.1 (padding) | Lemma 4.1 | Lemma 3.1 |
| Corollary 3.3 (Nguyen) | Corollary 4.3 | Corollary 3.3 |
| Theorem 3.5 (Thomas–Wollan) | – | Theorem 3.5 |
| Lemma 3.6 (knitting) | – | Lemma 3.6 |
| Lemma 3.8 (Delcourt–Postle Lemma 5.15) | – | Lemma 3.8 |
| Lemma 3.9 (Kawarabayashi) | – | Lemma 3.9 |
| Lemma 3.10 (Delcourt–Postle Lemma 6.2) | – | Lemma 3.10 |
| Theorem 3.11 (Kostochka, constant 30) | Theorem 3.11 (`Skeleton.lean` uses the current numbering here and for Proposition 5.5) | Theorem 3.11 |
| Theorem 3.13 (Duchet–Meyniel) | – | Theorem 3.13 (now Reed–Seymour, v <= 2 alpha had) |
| Lemma 3.14 (greedy colouring) | – | Lemma 3.14 |
| Theorem 3.15 (Norin–Steiner Theorem 4) | Theorem 4.15 | unnumbered (Subsection 3.4, the small-graph bound of Norin and Steiner; not formalised) |
| Lemma 3.17 (Norin–Steiner Corollary 17) | – | Lemma 3.15 |
| Lemma 3.18 (paths to a large set) | – | Lemma 3.16 |
| Theorem 4.1 (Wollan) | – | Theorem 6.1 (now in the form `massedUniversal_of_localClosure`) |
| Lemma 4.2 | – | Lemma 6.2 |
| Lemma 4.3 (massed pairs) | – | Lemma 6.3 |
| Lemma 4.4 (`L44`, C = 70) | – | Lemma 6.4 |
| Theorem 5.2 (`T52`, refined Lin) | – | Theorem 7.1 |
| Theorem 5.3 (Norin–Postle) | – | Theorem 3.12 |
| Lemma 5.4 (core lemma) | – | Lemma 7.2 |
| Lemma 5.5 (sharpened Mader) | Lemma 6.5 | Lemma 3.17 |
| Lemma 5.6 (averaging) | Lemma 6.6 | removed (proved inline in Step 6 of the proof of Theorem 7.1) |
| Lemma 6.1 (hub) | Lemma 7.1 | Lemma 4.1 |
| Lemma 6.2 (weaving lemma) | – | Lemma 4.2 |
| Theorem 6.3 | Theorem 7.3 | Theorem 4.3 |
| Corollary 6.4 (`cor:sep`) | Corollary 7.4 | removed; its function c_{6.4} is now c_{4.3}, defined in Theorem 4.3 |
| Theorem 7.1 (asymptotic bootstrap) | Theorem 8.1 | removed |
| Corollary 7.2 (c^(L)) | Corollary 8.2 | removed |
| Proposition 8.1 (`P81`) | – | Proposition 8.1 |
| Lemmas 9.1 and 9.2 (Norin–Steiner Lemmas 7 and 8) | Lemmas 10.1 and 10.2 | removed; Theorem 5.1 is Norin–Steiner's quantitative Theorem 2 and Lemma 5.2 is `parta_aeps_le` |
| Lemma 9.3 (base case) | Lemma 10.3 | Lemma 5.3 |
| Lemma 9.4 (level lemma, `LemmaLevel`) | Lemma 10.4 | Lemma 5.4 |
| Proposition 9.5 (schedule) | Proposition 10.5 | Proposition 5.5 |
| Lemma 9.6 (small values of a) | Lemma 10.6 | Lemma 5.6 |
| Corollary 9.7 (`AllScales`) | Corollary 10.7 | Corollary 5.7 |
| Corollary 9.8 | – | Corollary 9.1 |
| Lemma 9.9 (`WeaveFinalTop`) | Lemma 10.9 | Lemma 9.2 |
| Theorem 1.3 (main theorem) | – | Theorem 1.2 |

Some results of the paper are not mentioned in the Lean comments, or are formalised only through
`LinearHadwiger`. The paper states each of them in the form formalised:

- Lemma 3.1 (padding): `Pad.lean` (supplementary). The main proof uses only the case b = 0,
  `parta_woven_roots_pad` (`P81PartA.lean`), in Step 5 of the proof of Proposition 8.1.
- Theorem 3.4 (Menger): `HadwigerLean.SetMenger.exists_linkage_of_separator_lower_bound` and
  `VertexConnected.exists_AB_linkage`, for paths from A to B (first vertex in A, last vertex in B);
  trimming as in `exists_trimStartFromSet` and `exists_trimFinishToSet`.
- Lemma 3.7 (Delcourt–Postle Lemma 5.3): `HadwigerLean.Woven.exists_linkage_of_two_redundant_fans`
  (`HadwigerLean/Woven/RedundantMenger.lean`); double fans are `HadwigerLean.Woven.DoubleFan`.
- Lemma 3.16 (paths to a large set): (a) `parta_exists_double_fan_chromatic` (`DoubleFanTwo.lean`),
  used in Lemma 4.2, and applied inside a region in Step 2 of Proposition 8.1 as
  `parta_exists_double_fan_inside_connected_region` (`DoubleFanTwo.lean`; connectivity 2|W|);
  (b) `HadwigerLean.Woven.exists_mixed_linkage_clean_supported`, used in Proposition 8.1 (through
  `exists_stage_mixed_paths_indexed`); (c) `HadwigerLean.Woven.exists_mixed_linkage_clean_of_untrimmed`,
  used in Lemma 4.2 (through `exists_proxy_woven_of_mixed_fan`). The library lemma
  `exists_double_fan_inside_connected_region` (connectivity 3|W|) is not used.
- Theorem 6.1 (Wollan): `massedUniversal_of_localClosure` (`L44Defs.lean`), from Norin–Steiner's
  formalisation of Wollan's minimal-counterexample argument (Wollan's Theorems 2.1–2.3, including the
  exclusion of rigid separations and the Menger dichotomy); the paper's proof follows this route.
- Lemma 6.2: `L44.Lemma42`, with the hypothesis lambda > 1, which the paper uses to check condition (M1)
  as Norin–Steiner's `massed_of_connected_edge_budget` does (C(|X|+1, 2) < lambda |X|).
- The small-dense-subgraph theorem of Delcourt and Postle is formalised in `LinearHadwiger`
  (`small_connected_subgraph_of_density`, with an induced subgraph) but not used. The small-graph bound
  of Norin and Steiner (their Theorem 4) and Lin's theorem are quoted without numbers in the paper, are
  not used, and are not formalised.

Appendix B of the paper describes `LinearHadwiger`, the external results formalised on top of it,
and the final statement. Every numbered result of the paper is formalised, and every statement and
proof in the paper follows the Lean files.

Constants are named after results, so they change in the same way: c_{9.4}, c_{9.5} (= c*), c_{6.4},
C_{4.4}, omega_{5.2}, tau_{5.2}, C_{5.3}, Lambda^E_{6.2}, Lambda^U_{6.2}, Lambda_{9.9} and Lambda'_{9.9}
in the Lean comments are c_{5.4}, c_{5.5}, c_{4.3}, C_{6.4}, omega_{7.1}, tau_{7.1}, C_{3.12},
Lambda_E, Lambda_U (of Lemma 4.2), Lambda_{9.2} and Lambda'_{9.2} in the paper; C_{8.1} is
unchanged, and c_fin in the Lean comments is c_{1.2} in the paper. The constants are listed in Table 2 (Subsection 2.4) of the paper. Section references in the
Lean comments change accordingly. The map from section numbers in the Lean comments to the current
paper is as follows.

| Old numbering | One-higher files | Current paper |
|---|---|---|
| Sections 1–3 | Sections 2–4 | Sections 1–3 |
| Section 4 | Section 5 | Section 6 |
| Section 5 | Section 6 | Section 7 (except Theorem 3.12 and Lemma 3.17) |
| Section 6 | Section 7 | Section 4 |
| Section 7 | Section 8 | removed (proof now in the proof of Lemma 5.4) |
| Section 8 | Section 9 | Section 8 |
| Subsection 9.1 | Subsection 10.1 | Subsection 5.1 |
| Subsection 9.2 | Subsection 10.2 | Subsections 5.2 and 5.3 |
| Subsection 9.3 | Subsection 10.3 | Subsection 5.4 |
| Subsection 9.4 | Subsection 10.4 | Section 9 |
| Subsection 9.5 | Subsection 10.5 | Section 9 |

Supplementary files (not needed for `BSMain.lean`; standard axioms only, see `AxCheck.lean`):
`Pad.lean` (Lemma 3.1 for `HadwigerLean.Woven`), `Avg.lean` (old Lemma 5.6, an averaging lemma that
the current paper does not state; the proof of Theorem 7.1 proves the case it needs inline, as
`partb_avg_incidence` and `partb_dense_Rstar` in `T52PartB.lean`), and `Bootstrap.lean`,
`BootstrapLog.lean`, `BootstrapLevel.lean` (the arithmetic of old Corollary 7.2, Lemma 5.3 at
threshold 879.8, the thresholds of Lemma 5.4, Proposition 5.5 and Lemma 5.6; these check the arithmetic of a seven-step bootstrap schedule that differs from the one in the
paper, and are not used by the main theorem).

## Status

**The main theorem is fully verified.** `HadwigerConstant/MainMathlib.lean` states it using only
Mathlib notions (`SimpleGraph`, `SimpleGraph.induce`, `SimpleGraph.Connected`,
`SimpleGraph.Colorable`, `SimpleGraph.chromaticNumber`), in the same branch-set form as
Norin–Steiner's Mathlib statement `HadwigerLean.Deduction.theorem1_mathlib_proved`, but with an
explicit constant:

    theorem HadwigerConstant.colorable_of_no_clique_minor_model
        (V : Type u) [Fintype V] (G : SimpleGraph V) (t : ℕ)
        (h : ¬ ∃ B : Fin t → Set V,
          (∀ i, (G.induce (B i)).Connected) ∧
          (Pairwise fun i j => Disjoint (B i) (B j)) ∧
          (∀ i j : Fin t, i ≠ j → ∃ x ∈ B i, ∃ y ∈ B j, G.Adj x y)) :
        G.Colorable (1118430 * (t - 1))

That is, if G has no K_t minor then chi(G) <= 1118430 (t - 1). Equivalently, with the Hadwiger
number defined directly from Mathlib notions,

    noncomputable def HadwigerConstant.hadwigerNumber (G : SimpleGraph V) : ℕ :=
      sSup {n | ∃ B : Fin n → Set V,
        (∀ i, (G.induce (B i)).Connected) ∧
        Pairwise (fun i j => Disjoint (B i) (B j)) ∧
        ∀ i j, i ≠ j → ∃ x ∈ B i, ∃ y ∈ B j, G.Adj x y}

    theorem HadwigerConstant.chromaticNumber_le_mul_hadwigerNumber
        (V : Type u) [Fintype V] (G : SimpleGraph V) :
        G.chromaticNumber ≤ 1118430 * hadwigerNumber G

    theorem HadwigerConstant.colorable_mul_hadwigerNumber
        (V : Type u) [Fintype V] (G : SimpleGraph V) :
        G.Colorable (1118430 * hadwigerNumber G)

The branch sets are pairwise disjoint, induce connected (hence nonempty) subgraphs, and every two
of them are joined by an edge, so `hadwigerNumber G` is the largest n such that K_n is a minor of G.
The lemma `hadwigerNumber_eq_cliqueMinorNumber` shows that it equals Norin–Steiner's
`HadwigerLean.cliqueMinorNumber G` for finite G; the sanity checks `hadwigerNumber_le_card` and
`hadwigerNumber_completeGraph` (had(K_n) = n) are also proved. These theorems follow from

    theorem HadwigerConstant.BS.chromatic_le_mul_hadwiger :
      ∀ (V : Type u) [Fintype V] (G : SimpleGraph V),
        chromatic G ≤ 1118430 * cliqueMinorNumber G

in `HadwigerConstant/BSMain.lean`, where `chromatic G` is `ENat.toNat G.chromaticNumber`. All have
no hypotheses; `#print axioms` gives only `propext, Classical.choice, Quot.sound`.
There is no `sorry`, `axiom` or `native_decide` in `HadwigerConstant/` (nor in the
Norin–Steiner library at commit 9ef0db5, which is unmodified). Build and check with

    lake build HadwigerConstant.MainMathlib
    lake env lean HadwigerConstant/AxCheck.lean

Key steps: (A) in Step 7 of the weaving lemma (`weaveCore_holds`, `WVPartB.lean`), if G_3 has a
K_{2a} minor then Kawarabayashi's lemma (`KawaStep` with no pairs) makes it (a,0)-woven, and
otherwise G_4 is separated at b = 2a (b = min{2a,t} in Lemma 9.2) with separation cost Phi*b
(`partb_hPhi_sep`, which uses that chromatic numbers are integers), so
Lambda_E = (1+eta)(517.5+12Phi), Lambda_U = (1+eta)(897.5+10Phi); (B) the bootstrap uses
the level lemma (`LemmaLevel`, `lemmaLevel_holds` in `BSPartB.lean`: Gyarfas graphs
coloured by any earlier step at threshold T-0.1, slack 10^-4) and the schedule base (4.01, 0.49),
side step 615.6401 at exponent 0.7345, five main steps to 18964.5431 at 1.7125, final step
c* = 45024.9873 at 2.0792 (`levelBound_final` in `BSDefs.lean`); (C) the final constant is
c_fin = 1829.6 + 2*18000 + 24c* = 1118429.2952 (`Skeleton.lean`).

Alignment with the paper: the paper follows the Lean proof (base case from Norin–Steiner's quantitative
Theorem 2 with thresholds 1160, 1160.9 and 1161; Reed–Seymour in place of Duchet–Meyniel; Lemma 5.4 with
T >= 1000.9, 0 <= Phi <= 10^4, beta_G <= 1, (beta_G - 2 zeta)T >= 1 and zeta T >= 5; woven graphs with up to
b pairs; l-linked graphs without a lower bound on the order, as `KLinked`; Theorem 3.2 for induced
subgraphs; Theorem 3.4 (Menger), Lemma 3.7 and Lemma 3.16 in the forms of `LinearHadwiger` listed above;
Theorem 3.5 as Thomas–Wollan Corollary 1.2 only, with Corollary 1.3 derived where it is used; Theorem 3.11
with the consequences e(G) <= 30 s sqrt(log s) v(G) and chi(G) < 60 s sqrt(log s) + 1; Lemmas 3.14 and 3.15
in the formalised forms (`GreedyDM`, `Gyarfas`: Gyarfas graphs of order at most 2bk(k-1), packing blocks with
exactly k vertices); Lemma 3.17 with an induced subgraph; Lemma 4.1 via a smallest induced subgraph of
chromatic number at least q; Step 1 of Lemma 4.2 by Hall's theorem; the losses 92.5a+17, 137.5a+17,
179.5a+17 (uneven) and 85a+2, 172a+2 (even) in Lemma 4.2, with the same Lambda_E and Lambda_U;
Theorem 4.3 in the form chi < D(...) + 1 + (42 + Lambda) t; the numerical estimates of Lemmas 5.2, 5.4 and 5.6,
Proposition 5.5 and Lemma 9.2; small values of a coloured with (144.4 + 4*1161)a = 4788.4a;
Theorem 6.1 in the form `massedUniversal_of_localClosure`; Lemma 6.2 with lambda > 1;
Steps 4, 5 and 6 and Claim 2 of Theorem 7.1; the final step of Theorem 1.2 without integrality).
Some formalised statements are stronger than the paper's (for example real t in Lemma 6.3); the paper
says so where each such statement appears.

The components, in dependency order:

Theorem 3.11 (Kostochka's bound with the constant 30, as stated by Delcourt–Postle Theorem 4.3:
e(G) >= 30 s sqrt(log s) v(G) forces a K_s minor; hence e(G) <= 30 s sqrt(log s) v(G) and
chi(G) < 60 s sqrt(log s) + 1 without a K_s minor) is stated in the form formalised by Norin and
Steiner (`HadwigerLean.hasCliqueMinor_of_edgeDensity_ge`, `HadwigerLean.minor_free_edgeCount_le_kt`,
`HadwigerLean.chromatic_lt_kt_color_threshold`, `HadwigerLean.RootedDensity.densityForcesMinor_cliqueMatching`).
Every use of Theorem 3.11 in the main proof goes through these, as in the paper: the case
split of Theorem 1.2 at log log t = 18.4 (Case 1 and the case had(G) < 10^6), the bound
D(46a_0/3+4)+1 <= t/10 for log log t >= 18.4 (`WV.dBound_top`), Lemma 6.3, Theorem 7.1, and
the bound D(46a_0/3+4)+1 <= 10^-7 t in the level lemma (step (iii) of the proof of Lemma 5.4).

`HadwigerConstant/Skeleton.lean` proves

    chromatic_le_mul_hadwiger : NguyenCor → WeaveFinalTop →
      ∀ V [Fintype V] (G : SimpleGraph V),
        chromatic G ≤ 1118430 * cliqueMinorNumber G

with axioms only `propext, Classical.choice, Quot.sound` (no `sorry`).
The two hypotheses are Corollary 3.3 (Nguyen) and Lemma 9.2 at a = t of the paper.
Everything else in the final proof (Theorem 1.2) is checked: the trivial cases,
Case 1 (log log t < 18.4) via Theorem 3.11 with the constant 30, as formalised by Norin and
Steiner (`chromatic_lt_kt_color_threshold`: chi < 60 e^9.2 t + 1 < 600000 t + 1), Case 2, the real
arithmetic, and the conversion from had(G)+1 to had(G).

`HadwigerConstant/Mader.lean` proves Lemma 3.17 (sharpened Mader) unconditionally
(`mader_sharp`; axioms `propext, Classical.choice, Quot.sound`).

`HadwigerConstant/Hub.lean` proves Lemma 4.1 (the hub) from the density form of
Thomas–Wollan (hypothesis `TWDensity`), together with a vertex-critical-subgraph lemma.

`HadwigerConstant/TW16*.lean` prove Thomas–Wollan Theorem 1.6 (the 5k form):

    theorem16Strong_of_egawaKKY : EgawaKKY → ∀ V G k, (∀ x, 5k ≤ deg x) → |V| ≤ 10k →
      ∃ T, 2k ≤ |T| ≤ 10k ∧ KLinked G[T] k

(`TW16Main.lean`). The hypothesis `EgawaKKY` is Thomas–Wollan's Theorem 4.1, the
minimum-degree form of Kawarabayashi–Kostochka–Yu (CPC 2006) Theorem 1.1, and it is
proved in `KKY*.lean` following KKY Section 3 (`KKY_blueprint.md` records several small
gaps in the published proof and their fixes). So `KKYMain.lean` proves
`egawaKKY_holds` and `theorem16Strong_holds` unconditionally (axioms `propext,
Classical.choice, Quot.sound`). The proof follows TW Section 4
(Claims 4.2–4.20); `TW16_blueprint.md` records the proofs, including fixes of
several small gaps in the published argument.

`HadwigerConstant/TWD*.lean` prove the density form of Thomas–Wollan (Corollary 1.2:
2k-connected with at least 5k|V| edges implies k-linked) as `twDensity_holds`, by
adapting Norin–Steiner's massed-pair chain from the constant 8 to 5 and feeding it
`theorem16Strong_holds`. Hence `TWDMain.lean` proves the hub, Lemma 4.1, unconditionally
(`hub_unconditional`; axioms `propext, Classical.choice, Quot.sound`).

`HadwigerConstant/L44*.lean` prove Lemmas 6.3 and 6.4 (`lemma43_holds`, `lemma44_holds`, and
the integer form `lemma44Nat_holds`: a 9t-connected graph with e >= 70t v is
(2x, floor(4.004t))-woven, for log t >= 1.6e6), reusing Norin–Steiner's formalisation of
Wollan's minimal-counterexample argument (`L44Main.lean`; standard axioms only).

`HadwigerConstant/T52*.lean` prove Theorem 7.1 (refined Lin, omega = 0.0044, tau = 4.56e18) as
`theorem52_holds` (the induced form stated in the paper) and `theorem52Subgraph_holds` (embedding form),
using Norin–Steiner's formalised Norin–Postle bound (C = 6400) and core lemma, and Theorem 3.11
(`T52Main.lean`; standard axioms only).

`HadwigerConstant/P81*.lean` prove Proposition 8.1 (C_{8.1} = 18000; both the claim (dagger) and the
bound on inseparability) from Nguyen's Corollary 3.3 (`prop81_of_nguyen`, `dagger_of_nguyen` in
`P81Main.lean`; standard axioms), adapting Norin–Steiner's formalisation of Delcourt–Postle Lemma 6.4
and using Theorem 7.1, Lemma 6.4 and the Thomas–Wollan density form (for Lemma 3.6).

`HadwigerConstant/NGU*.lean` prove Nguyen's theorem (Theorem 1.1 of the journal version, Theorem 1.2 of arXiv:2206.00561v2, which the Lean comments cite) and hence Corollary 3.3 (`nguyenCor_holds`), so
Proposition 8.1 is unconditional (`prop81_holds`), and `NGUMain.lean` proves the main theorem
`chromatic_le_mul_hadwiger_of_weave : WeaveFinalTop → chromatic G ≤ 1118430 * cliqueMinorNumber G`
(standard axioms). `NGU_blueprint.md` records two small gaps in Nguyen's Section 4.3 (the sign of x_i, and
Claim 4.13 when I_1 is empty) and their fixes, neither affecting the statement.

`HadwigerConstant/WV*.lean` prove the weaving induction: Lemma 4.2 (both schemes), Theorem 4.3 and
old Corollary 6.4 unconditionally, and Lemma 9.2 / `WeaveFinalTop` from Corollary 5.7 (`AllScales`). Hence
`WVMain.lean` proves `chromatic_le_mul_hadwiger_of_allScales : AllScales → chromatic G ≤ 1118430 *
cliqueMinorNumber G` (standard axioms). Corollary 5.7 is proved in `BS*.lean` (below).

`HadwigerConstant/BS*.lean` prove the bootstrap (Lemma 5.3, the level lemma
`LemmaLevel` = Lemma 5.4, Lemma 5.6, Proposition 5.5 with c* = 45024.9873) and
Corollary 5.7 (`allScales_holds`), and `BSMain.lean` proves the main theorem
`chromatic_le_mul_hadwiger` with no hypotheses.
