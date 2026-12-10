# Provenance of the arithmetic modules

## Source and scope

The upstream source is [openai/math](https://github.com/openai/math/tree/3344da59991ed94f9ba711217b29c1d760badfa6),
commit `3344da59991ed94f9ba711217b29c1d760badfa6`. This folder contains 1,466 modules
from that source: 13 under `NumberTheory/EgyptianFractions`, 60 under
`NumberTheory/Jacobsthal`, and 1,393 under `NumberTheory/TwoPoint`.
Only modules needed by the paper's transitive import closure are included.

Before the relocation described below, all 1,466 source files matched the
public upstream Git blobs byte for byte. `SOURCE_MANIFEST.tsv` gives each
original path, pinned commit, Git blob digest and SHA-256 digest, together
with the SHA-256 digest of the current repository file.

The same folder also contains 133 original project extensions. They are
marked `project-extension` in the manifest, with only their current
repository paths and file digests; no upstream authorship is claimed for them. These
extensions are covered by the repository's Apache License 2.0.

## Changes

Upstream import paths and namespace references rooted at `OAI` are renamed
to `LambertDigits.ThirdParty.Arithmetic`. References to the selected
`StrongPNT` and `PrimeNumberTheoremAnd` compatibility modules are relocated
to the corresponding folders below `LambertDigits.ThirdParty`.
Unneeded modules are omitted. Working comments are removed, mathematical
documentation is retained where applicable, and each retained source has
a relocation notice. Proof tokens in the 1,466 upstream modules are
unchanged apart from these identifier replacements.

The 133 project extensions use the current English module and declaration
names. Their separate origin is recorded explicitly in the manifest.

## License and citation material

`LICENSE` is an unmodified copy of the Apache License 2.0 from the pinned
upstream repository. Its root `LICENSE` and `lean/LICENSE` are byte
identical. SHA-256: `c71d239df91726fc519c6eb72d318ec65820627232b2f796219e87dcf35d0ab4`.

The pinned upstream repository root and its `lean` directory contain no
`CITATION.cff` or `NOTICE` file. The paper cites the upstream mathematical
development in its bibliography. The license of the separate StrongPNT
source is discussed in that source's own `PROVENANCE.md`.
