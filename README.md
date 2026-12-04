# Hadwiger200

Lean verification accompanying *Every K_(t+1)-Minor-Free Graph is 200t-Colourable*
by Luke Postle and David R. Wood.

[Read the paper (PDF)](main.pdf).

The two main theorems have been verified.

This directory is a standalone source project. It follows the manuscript proof
and uses mathlib. The exact main theorems are
`HadwigerConstant.ordinary_main` and `HadwigerConstant.list_main` in
[Hadwiger200/Main.lean](Hadwiger200/Main.lean). They prove chi(G) <= 200 * had(G) and
chi_list(G) <= 219 * had(G) for every finite simple graph, including the null
graph. The list result includes arbitrary colour palettes.

Of the 66 numbered statements, 64 are complete. The broader general Azuma and
Chernoff formulations in 3.14 and 3.15 remain partial. Their exact finite forms
used in both main proofs are complete. The checked
snapshot contains 7476 registered public theorems
and audits all 24067 project declarations.
The exact completed paper labels and source fingerprints are recorded in
VERIFICATION-STATUS.json. The full statement inventory is in proof-map.json.
Both main statements are unconditional. Definitions and conditional helper
interfaces are distinguished from their proved input facts in the proof map.

## Build

Install Lean through elan, then run these commands in this directory:

    lake exe cache get
    lake build

The lean-toolchain file selects Lean 4.32.1. The supplied lake-manifest.json
locks mathlib and its dependencies. The mathlib revision is
520045ab14e26149ee970e2e617ca04b09bde5d6.
The first build requires internet access to fetch these dependencies and caches.
Generated .lake files are build cache and are outside the source manifest.

Hadwiger200.lean imports every checked project module and the complete
axiom audit. The audit rejects admitted proofs and mathematical axioms beyond
the standard Lean logical axioms propext, Classical.choice and Quot.sound.
Targets.lean defines the two main propositions. Their proved status is recorded
explicitly rather than inferred from whether the project builds.

## Relation to the manuscript

The manuscript commit and SHA256 are in VERIFICATION-STATUS.json. Source-line
references in proof-map.json refer to that pinned main.tex. The manuscript is
not required to compile the Lean project. No TeX source is included here.
MANUSCRIPT-CORRESPONDENCE.json records the current manuscript hash and the
changes since the verified snapshot. The manuscript has subsequently undergone
notation, terminology, attribution and exposition revisions. Its text and line
numbers differ from the verified snapshot. The statement labels are retained.
Source-line references and source fingerprints in proof-map.json and
VERIFICATION-STATUS.json continue to identify the pinned verified snapshot.
The current correspondence records the comparison with the revised manuscript.
Four Lean documentation comments have since been corrected. Two described
the main theorems as unproved. The other two, in
Hadwiger200/Graph/WoodExtremalInput.lean and
Hadwiger200/Graph/FractionalDualBound.lean, described results proved
elsewhere in the project as unproved. Only comment text changed. The proof
declarations are unchanged. The entry filename and corresponding build target
are now Hadwiger200.lean and Hadwiger200. The source directory is named
Hadwiger200. The theorem namespaces and mathematical proofs are unchanged.
MANUSCRIPT-CORRESPONDENCE.json lists these changes, with the verified and
current hashes of the two modules whose hashes VERIFICATION-STATUS.json records.


This distribution contains the checked Lean source modules, their project
dependency closure, the numerical scripts and supporting documentation.
Development drafts, local build caches and working logs are retained separately. SOURCE-MANIFEST.json lists the exact ancillary source-file hashes.

Cited proof developments are included under the corresponding Vendor directories.
Each imported source cohort retains its attribution, supplied licence information,
original README, and original/adapted source fingerprints in PROVENANCE.json.
Statements about other manuscripts in those original READMEs describe their source
projects. The verification status of this manuscript is recorded above and in
VERIFICATION-STATUS.json.

## Licence

The vendored directories keep their own licences.
Hadwiger200/NorinSteiner/Vendor contains code of Norin and Steiner under
the Apache License 2.0, whose text is in SOURCE-LICENSE-Apache-2.0.txt there.
Its SOURCE.md and PROVENANCE.json describe the changes made.
Hadwiger200/WoodExtremal/Vendor and
Hadwiger200/NorinSteiner/Vendor/WoodTweaking contain Lean developments by
D. R. Wood, a co-author of this paper, who permits their redistribution here.
The remaining files were written for this paper and are distributed under the
same licence as the arXiv submission.

## Numerical certificates

The two numerical scripts named in the appendix are included in this directory.
They use Python 3 and its standard library. From this directory, run:

    python3 hadwiger-200-smallgraphs-check.py
    python3 hadwiger-200-check.py

Each script writes its JSON certificate beside itself. The small-graph script
also checks the district and history estimates. The 200/219 script checks the
recursive and final construction parameters and uniform constants. These are
numerical checks. The graph-theoretic arguments and monotonicity arguments are
given in the manuscript.

When main.tex is in this directory or its parent directory, also run:

    python3 hadwiger-200-check.py --check-tex

This option compares the displayed numerical claims and both reservation tables
with the certificate. The checks without this option do not require main.tex.
SOURCE-MANIFEST.json includes the hashes of both scripts.

The current module-path prefix is `Hadwiger200`. The theorem namespace remains
`HadwigerConstant`. Historical module paths and fingerprints in the pinned
verification records retain the original prefix. Current source hashes are in
SOURCE-MANIFEST.json. This folder rename was checked by comparing the original
and current sources and resolving imports. The verification was not rebuilt.
