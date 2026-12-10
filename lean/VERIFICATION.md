# Verification results

Verification date: **2026-12-10**.

## Scope

The repository contains **7,498 required proof modules and one audit
module**, for **7,499 modules** in total. The default build covers
`LambertDigits` and `LambertDigits.PaperAudit`. The Lake configuration is
not counted as a proof module.

All **67 statement entries** in Appendix H are covered. The combined
audit includes `LambertDigits.Pisot.Rates.Effective.witnesses`. For
Theorem F.27 and Lemma F.29, two primitive recursive programs use the
coded minimal polynomial to approximate the conjugates to prescribed
dyadic accuracy and to give rational Gibbs and mixing constants.
The rate constant and mass threshold are explicit real formulas in the
algebraic data and the inputs of Theorem F.19. The scale threshold
requires a bound for reaching a given active mass, which can also be
obtained from an enumeration of the active primes. Remarks 9.9 (entropy)
and 9.11 (subsum value sets) are outside the formalization.

## Recorded checks

| Check | Observed result |
| --- | --- |
| Lean | 4.34.1 |
| Mathlib | `d13f23b723b8a846827a245b89c10fc7d3f11612` |
| Initial local proof artifacts | 0 |
| Official dependency cache | `lake exe cache get`, exit 0 |
| Completed project build | `lake build`, exit 0; up to eight concurrent Lake jobs and one compiler thread per module |
| Default elaboration budget | 400,000 heartbeats, a finite resource limit configured in `lakefile.lean` |
| Subsequent no-build check | `lake --log-level=error build --no-build`, exit 0; an up-to-date result was observed (6.199 seconds) |
| Public statement types | All 67 entries printed and checked |
| Transitive axioms | All 67 entries and their combined audit use only `propext`, `Classical.choice`, `Quot.sound` |
| Source trust scan | 7,499 modules; no forbidden construct, unknown or trust-sensitive option, unresolved local import or import cycle |
| Source/artifact binding | Current source bytes, build traces and compiled artifacts checked together |

The project build began without local proof artifacts. Dependency objects
came from the official cache for the pinned Mathlib revision. Valid
artifacts were retained during incremental continuation, including a
rebuild of affected modules after comment edits and the addition of
the algebraic algorithms and further cases of Corollary F.39. The elapsed
time from the first cold project build to the first complete default build
was 2 h 15 min 53 s, including targeted builds and controlled restarts.
The last uninterrupted default build phase took 0 h 14 min 31 s.
A further incremental build took 12.580 seconds.
All recorded checks ran in the same environment. Full compiler output
and compiled objects are not included in the source distribution.

The recorded build used advisory Linux paging hints and removed redundant
setup JSON files for completed modules to reduce resource use. These measures
changed no sources, proof checking or compiled proof artifacts. Resource use
without these measures was not measured. All required ported sources are
included in this repository.

In an additional check, Lean's `leanchecker` replayed the declarations of
the 118 new modules for Proposition F.38 and Corollary F.39 and the 29
modules for the algorithms in Theorem F.27 and Lemma F.29. The checker used
each module's import environment and exited successfully. This check
does not cover a replay of the full project from an empty environment.
The compact record is [kernel-replay.json](verification/kernel-replay.json).

## Evidence and reproduction

The compact records under [verification/](verification/) include:

- [statement-types.txt](verification/statement-types.txt): the public statement types;
- [axioms.txt](verification/axioms.txt): the individual and combined transitive axiom lists;
- [core-source-manifest.json](verification/core-source-manifest.json): source inventory, imports and hashes;
- [trust-summary.json](verification/trust-summary.json): the static source-command scan and all observed option names;
- [build-summary.json](verification/build-summary.json): observed build and audit outcomes;
- [build-artifact-bindings.json](verification/build-artifact-bindings.json): the source and artifact binding;
- [paper-binding.json](verification/paper-binding.json): the hashes of the two supplied PDFs;
- [paper-and-numerics.json](verification/paper-and-numerics.json): typesetting, certificates and figure reproduction.

Run the workflow described in [README.md](README.md) to create a new local
verification record. The source and trust scans describe the files and
commands they inspect. Lean's kernel checks proof terms; the axiom audit
reports their transitive dependencies. The printed types and Appendix H
identify the precise mathematical statements covered by these checks.

## Paper and exact computations

The supplied complete paper has **158 pages** and its overview
has **9 pages**. Both were rebuilt successfully, with no unresolved
or duplicate references, duplicate PDF destinations, overfull boxes or
LaTeX or package warnings. The PDFs retain the intended Latin Modern fonts
and page margins and name Stefan Ringer as their sole author.
The complete paper has one nonfatal pdfTeX font-expansion diagnostic.
The overview has none. All fonts are embedded. This diagnostic and the
Underfull box diagnostics are recorded separately in the rendering evidence.

All four certificate scripts were rerun and reproduced their supplied
results byte for byte. Three plot scripts reproduced four figure files
byte for byte. The large digit simulation through `2^34` was not rerun;
the paper retains the rounded frequencies from those experiments. The
underlying counts are not included in the repository. The
certificates concern limiting laws and provide no effective convergence
rate for the binary digits of the Erdős–Borwein constant.

## Third-party sources

The seven modules in `ThirdParty/StrongPNT` come from the Lean 4.34.1
compatibility port in `openai/math`, which adapts StrongPNT. They are
not covered by this repository's licenses. See [THIRD_PARTY.md](THIRD_PARTY.md),
[NOTICE](../NOTICE) and the source's
[PROVENANCE.md](LambertDigits/ThirdParty/StrongPNT/PROVENANCE.md).
