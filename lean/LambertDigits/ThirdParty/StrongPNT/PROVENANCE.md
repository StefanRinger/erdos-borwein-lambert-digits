# Provenance of the strong prime number theorem modules

## Source and compatibility port

The seven modules needed by the paper's transitive import closure are
taken from the Lean 4.34.1 compatibility port in `openai/math`, which
adapts [StrongPNT](https://github.com/math-inc/strongpnt/tree/2f5835c322314f55f1026ec2f139d704b7c45c69)
(`math-inc/strongpnt`, commit `2f5835c322314f55f1026ec2f139d704b7c45c69`).
The proof code is unchanged apart from module relocation. The seven
modules are not covered by this repository's licenses.
The StrongPNT README credits PrimeNumberTheoremAnd for part of the development.

The selected compatibility copies are supplied by
[`lean/patches/StrongPNT-lean4341.patch`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/patches/StrongPNT-lean4341.patch)
in `openai/math`, commit `3344da59991ed94f9ba711217b29c1d760badfa6`. Before the final
module relocation, all 7 included files match the additions in that
public patch byte for byte. The complete patch's SHA-256 is
`2cac5cbef22987314f9293bebcf243d0a3341caaf0227925d1f8d4c31be924d7`.

`SOURCE_MANIFEST.tsv` records both upstream repositories, exact commits,
original file digests, the digest of each compatibility copy before the
final relocation, and the digest of the current repository file. Files
outside the import closure are omitted.

## Changes

The accompanying `PORTING_CHANGES.diff` records every remaining code-line
change from the pinned original files to the compatibility copies, after the
following normalization on both sides: remove nested Lean comments, discard
blank lines, and trim trailing whitespace. On the adapted side only, remove
the outer `namespace Erdos970` / `end Erdos970` wrapper, map imports rooted at
`StrongPNT.Erdos970` and `PrimeNumberTheoremAnd.Erdos970` to the corresponding
original roots, and identify `MertensClassical` with `IEANTN.Mertens`. All
other code changes remain in the diff, including namespace qualifications,
metadata removal, declaration changes, and proof adjustments. Its line
numbers refer to this normalized representation; it is a comparison record,
not an executable patch against the current tree.

For the current repository, import roots are relocated mechanically to
`LambertDigits.ThirdParty.StrongPNT` and
`LambertDigits.ThirdParty.PrimeNumberTheoremAnd`. Existing mathematical
namespaces, including `Erdos970`, are retained. Working comments are removed,
and each source file carries a relocation notice. These final changes do
not alter proof tokens other than the stated identifier relocation.

| Original file | Adapted file | Changes beyond the common relocation |
| --- | --- | --- |
| `PNT1_ComplexAnalysis.lean` | `Erdos970/PNT1_ComplexAnalysis.lean` | Complex-analysis compatibility updates: current metric-ball names, predicate-set and derivative APIs, explicit qualifications, tactic adjustments, and unused-binder names; diagnostic commands are removed. |
| `PNT2_LogDerivative.lean` | `Erdos970/PNT2_LogDerivative.lean` | Logarithmic-derivative compatibility updates and unused-binder names; the propositional declaration `ball_containment` is expressed as a theorem. |
| `PNT3_RiemannZeta.lean` | `Erdos970/PNT3_RiemannZeta.lean` | Zeta-function compatibility updates, predicate-set and convexity APIs, and unused-binder names; a local embedding lemma receives the nonconflicting name `pnt_nnreal_isEmbedding_coe`. |
| `PNT4_ZeroFreeRegion.lean` | `Erdos970/PNT4_ZeroFreeRegion.lean` | Zero-free-region proof adjustments for the current APIs, explicit names and unused-binder names; diagnostic commands are removed. |
| `PNT5_Strong.lean` | `Erdos970/PNT5_Strong.lean` | Current import locations and an explicit smooth-existence import; Mellin-transform and inversion bridges; three collision-prone auxiliary names receive the `strongPnt_` prefix; proof, tactic and elaboration updates; redundant local options and diagnostics are removed. |
| `Z0.lean` | `Erdos970/Z0.lean` | Root namespace qualifications and current proof API adjustments. |
| `ZetaZeroFree.lean` | `Erdos970/ZetaZeroFree.lean` | The current function-property tactic import, root namespace qualifications and proof API adjustments; an obsolete lemma-command option is removed. |
