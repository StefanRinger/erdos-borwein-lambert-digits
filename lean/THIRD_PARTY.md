# Third-party sources

The local import closure contains three externally sourced families.
Only the required modules are included. Each family has a source manifest
and a provenance record identifying the pinned source and modifications.

| Source | Required modules | Pinned revision | License status |
| --- | ---: | --- | --- |
| [openai/math](https://github.com/openai/math) | 1,466 | `3344da59991ed94f9ba711217b29c1d760badfa6` | Apache 2.0; upstream license retained byte for byte |
| [openai/math](https://github.com/openai/math) (port of StrongPNT) | 7 | `3344da59991ed94f9ba711217b29c1d760badfa6` | not covered by this repository's licenses |
| [PrimeNumberTheoremAnd](https://github.com/AlexKontorovich/PrimeNumberTheoremAnd) | 14 | `c39a751132c88b6e8080b74c74023fd95b3d8be0` | Apache 2.0; upstream license and citation retained byte for byte |

The [Arithmetic provenance](LambertDigits/ThirdParty/Arithmetic/PROVENANCE.md)
distinguishes the 1,466 upstream modules from 133 original project
extensions in the same directory. Those extensions are not attributed
to the upstream authors.

The two prime-number-theorem families use the compatibility ports
published in the pinned openai/math source. Their provenance records
describe the changes from the original projects, followed by the
module and namespace relocation in this repository:

- [StrongPNT provenance](LambertDigits/ThirdParty/StrongPNT/PROVENANCE.md)
- [PrimeNumberTheoremAnd provenance](LambertDigits/ThirdParty/PrimeNumberTheoremAnd/PROVENANCE.md)

The Lean 4.34.1 port of StrongPNT adapts `math-inc/strongpnt` at commit
`2f5835c322314f55f1026ec2f139d704b7c45c69`. The seven modules retain
the port's proof code apart from module relocation.

The source `LambertDigits/Primes/SiegelWalfisz/L1Kernel.lean` also retains
an Apache attribution to Michael Stoll, David Loeffler and Chris Birkbeck
for its mathematical library source. Its copyright notice is preserved,
and the [Mathlib license](LambertDigits/Primes/SiegelWalfisz/LICENSE)
is retained byte for byte.

Lean, Mathlib and their transitive dependencies are fetched at their
pinned versions and retain their upstream licenses. They are not
vendored as build artifacts. The original repository code is under
[Apache 2.0](../LICENSE), and the paper under [CC BY 4.0](../paper/LICENSE).
Dependency authorship does not imply authorship or endorsement of
this paper's results.
