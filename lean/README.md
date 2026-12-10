# Lean formalization

The package and namespace are **`LambertDigits`**. The public entries are:

| Entry | Purpose |
| --- | --- |
| `LambertDigits.Paper` | The 67 statement entries in Appendix H, each with its paper label and number |
| `LambertDigits.PaperAudit` | Printed statement types, individual transitive axiom lists and a combined interface audit |

The default `lake build` includes the collection root and the audit. Only
the repository-local import closure of the paper entry points is included:
7,498 required proof modules plus the audit module, for 7,499 in total.
The lakefile is configuration and is not included in this module count.

## Build and audit

Install Git and Elan. The audit also requires Bash and Python 3.
Run the following commands from this directory:

```sh
lake exe cache get
LEAN_NUM_THREADS=8 lake build
```

The Lake configuration uses one compiler thread per own module. The
`LEAN_NUM_THREADS` setting controls Lake's concurrent work; reduce it
on a machine with less memory. Up to eight concurrent jobs were used for
the recorded build. Toolchain and dependency revisions are fixed by
`lean-toolchain` and `lake-manifest.json`; do not run `lake update`
when reproducing this version.

The official Mathlib cache supplies dependency artifacts. No project
objects are shipped. A fresh copy therefore compiles the complete local
proof closure. The pinned versions are Lean **4.34.1** and Mathlib
**`d13f23b723b8a846827a245b89c10fc7d3f11612`**.

The audit checks both supplied PDFs against `verification/paper-binding.json`.
Run it before typesetting, or rebuild the paper in a separate copy.
For the complete build and audit workflow, run:

```sh
LEAN_NUM_THREADS=8 bash scripts/build-paper-release.sh
```

The script writes new local verification output under `.local-verification/`.
Its source and trust checks can also be run separately:

```sh
python3 scripts/core-source-manifest.py --entry LambertDigits --entry LambertDigits.PaperAudit
python3 scripts/core-trust-scan.py --entry LambertDigits --entry LambertDigits.PaperAudit
```

After building, run `lake env lean LambertDigits/PaperAudit.lean` to
display the 67 statement types and the axiom lists. Compare them with
[statement-types.txt](verification/statement-types.txt) and
[axioms.txt](verification/axioms.txt). To repeat the separate check of
the new modules, prefix the `command` array recorded in
[kernel-replay.json](verification/kernel-replay.json) with `lake env`.

The expected transitive axiom lists are subsets of `propext`,
`Classical.choice` and `Quot.sound`. Check the theorem types as well
as these lists: kernel acceptance does not establish that a formal
statement expresses the intended printed claim. See
[VERIFICATION.md](VERIFICATION.md) for the recorded results and scope.

## Organization

The modules under `LambertDigits/` are arranged by mathematical topic:
arithmetic and probability inputs, Poisson counting, correlations,
resonance, entropy, Pisot bases, profiles, and number-field applications.
The 67 entries in `LambertDigits/Paper.lean` are the stable starting point for reading
the formal results. Their imported proof components carry the detailed
hypotheses and constructions.

| Topic | Source directories |
| --- | --- |
| Representation counts and Poisson laws | [Poisson](LambertDigits/Poisson/), [Additive](LambertDigits/Additive/), [Pairs](LambertDigits/Pairs/) |
| Prime inputs and correlations | [Primes](LambertDigits/Primes/), [Sieve](LambertDigits/Sieve/), [Correlation](LambertDigits/Correlation/) |
| Normality and resonant digit laws | [Normality](LambertDigits/Normality/), [Resonance](LambertDigits/Resonance/), [Binary](LambertDigits/Binary/) |
| Pisot bases and thin perturbations | [Pisot](LambertDigits/Pisot/), [Thin](LambertDigits/Thin/) |
| Profiles and word-frequency rates | [Profiles](LambertDigits/Profiles/), [Rates](LambertDigits/Rates/) |
| Ideal Lambert series and applications | [NumberFields](LambertDigits/NumberFields/), [Applications](LambertDigits/Applications/) |
| Probability, entropy and linear forms in logarithms | [Probability](LambertDigits/Probability/), [Entropy](LambertDigits/Entropy/), [LinearForms](LambertDigits/Transcendence/LinearForms/) |

Three source families are retained under `LambertDigits/ThirdParty/`,
with individual provenance and source manifests. The Arithmetic directory
also identifies 133 original extension modules. See
[THIRD_PARTY.md](THIRD_PARTY.md) for attribution. The seven modules in
`ThirdParty/StrongPNT` come from the Lean 4.34.1 compatibility port in
`openai/math`, which adapts StrongPNT. They are not covered by this
repository's licenses.

## Coverage

All 67 entries in Appendix H are covered. For Theorem F.27 and Lemma F.29,
`LambertDigits.Pisot.Rates.Effective.witnesses` in the audit includes
the proofs of both computability specifications and the relative
rate bound. See [Extraction.lean](LambertDigits/Pisot/Effective/Extraction.lean).
The rate uses the finite-type and growth inputs of Theorem F.19 and a
bound for reaching the required active mass. Remarks 9.9 (entropy)
and 9.11 (subsum value sets) are outside the formalization.

The exact numerical certificate scripts are under `../certificates/`.
The paper explains how their bounds enter the proved limiting laws.
Neither the source scan nor a successful build supplies an effective
convergence rate for the binary digits of the Erdős–Borwein constant.

## License

Original code, scripts and repository documentation are under
[Apache 2.0](../LICENSE). The paper is under [CC BY 4.0](../paper/LICENSE).
Third-party rights and notices remain separate; see [NOTICE](../NOTICE)
and [THIRD_PARTY.md](THIRD_PARTY.md).
