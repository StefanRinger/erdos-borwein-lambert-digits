# Provenance of the prime number theorem modules

## Source and compatibility port

The original source is [PrimeNumberTheoremAnd](https://github.com/AlexKontorovich/PrimeNumberTheoremAnd/tree/c39a751132c88b6e8080b74c74023fd95b3d8be0),
commit `c39a751132c88b6e8080b74c74023fd95b3d8be0`. This folder contains 14 modules
needed by the paper's transitive import closure. Original source bytes
were checked against the public Git blobs at that commit.

The selected compatibility copies are supplied by
[`lean/patches/PrimeNumberTheoremAnd-lean4341.patch`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/patches/PrimeNumberTheoremAnd-lean4341.patch)
in `openai/math`, commit `3344da59991ed94f9ba711217b29c1d760badfa6`. Before the final
module relocation, all 14 included files match the additions in that
public patch byte for byte. The complete patch's SHA-256 is
`0890432340c0025973bcfe070b634355fa366cc831595f68526e4c73c8903d82`.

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
| `Auxiliary.lean` | `Erdos970/Auxiliary.lean` | Explicit real/complex derivative qualifications and root namespace access; the original copyright header is retained. |
| `EulerMaclaurin.lean` | `Erdos970/EulerMaclaurin.lean` | The outer module/public-section syntax is removed for the isolated compatibility copy. |
| `Fourier.lean` | `Erdos970/Fourier.lean` | Current simplification lemmas and namespace access for the Fourier calculations. |
| `Mathlib/Algebra/Notation/Support.lean` | `Erdos970/Mathlib/Algebra/Notation/Support.lean` | Support notation is explicitly rooted at `_root_.Function.support`. |
| `Mathlib/Analysis/SpecialFunctions/Log/Basic.lean` | `Erdos970/Mathlib/Analysis/SpecialFunctions/Log/Basic.lean` | Only the common wrapper, import relocation and comment changes; normalized code is otherwise identical to upstream. |
| `MellinCalculus.lean` | `Erdos970/MellinCalculus.lean` | Blueprint metadata and its supporting import are removed; root/local namespace qualifications, support lemmas, an explicit integrability conversion and a conversion-tactic adjustment support the current APIs. |
| `IEANTN/Mertens.lean` | `Erdos970/MertensClassical.lean` | The selected classical Mertens development is exposed as `MertensClassical`; blueprint metadata is removed and root/local namespaces and an eventual-equality lemma are explicitly qualified. |
| `Rectangle.lean` | `Erdos970/Rectangle.lean` | Blueprint metadata and a local lint option are removed; the neighborhood-basis lemma is qualified explicitly. |
| `ResidueCalcOnRectangles.lean` | `Erdos970/ResidueCalcOnRectangles.lean` | Blueprint metadata and redundant local options are removed; continuous-on rectangle lemmas and a complex inverse identity receive explicit qualifications. |
| `SmoothExistence.lean` | `Erdos970/SmoothExistence.lean` | Blueprint support and metadata, together with an obsolete lemma-command option, are removed from the selected smooth-function construction. |
| `Sobolev.lean` | `Erdos970/Sobolev.lean` | Only the common wrapper, import relocation and comment changes; normalized code is otherwise identical to upstream. |
| `Tactic/AdditiveCombination.lean` | `Erdos970/Tactic/AdditiveCombination.lean` | The supporting Mathlib tactic namespace is opened explicitly; the original copyright and author header is retained. |
| `ZetaBounds.lean` | `Erdos970/ZetaBounds.lean` | The generic zero-free and logarithmic-derivative interfaces are specialized to the exponents 9 and (9, 9); natural powers replace real powers where equivalent for this specialization. Unused generic wrappers and one unused small-height strengthening are omitted. Blueprint metadata, qualifications and proof scripts are adapted. |
| `ZetaConj.lean` | `Erdos970/ZetaConj.lean` | Blueprint support and metadata and redundant local options are removed from the selected conjugation lemmas. |

## License and citation material

`LICENSE` and `CITATION.cff` are byte-identical copies from the pinned
PrimeNumberTheoremAnd upstream. The license is Apache 2.0.

| File | SHA-256 |
| --- | --- |
| `LICENSE` | `c71d239df91726fc519c6eb72d318ec65820627232b2f796219e87dcf35d0ab4` |
| `CITATION.cff` | `8e74799dcd66954013a52fd0f2ce7532b8b9667ecab75d87c233761ce24df30e` |

The original copyright and author headers are retained verbatim in
`Erdos970/Auxiliary.lean` (Michael Stoll) and
`Erdos970/Tactic/AdditiveCombination.lean` (Abby J. Goldberg, Mario
Carneiro, and Heather Macbeth). The compatibility patch had omitted
those comments; restoring them does not change the Lean code tokens.
