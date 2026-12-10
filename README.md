# The Erdős–Borwein constant and the digits of Lambert series

Paper and Lean 4 formalization by **Stefan Ringer** (December 2026).

**Read:** [Overview, 9 pages (PDF)](paper/overview.pdf) · [Complete paper, 158 pages (PDF)](paper/erdos_borwein_lambert_digits.pdf)

## Main results

- **The Erdős–Borwein constant** $E(2)=\sum_{n\ge1}1/(2^n-1)$ is not simply normal in base two. Every binary word has a positive natural frequency, given by an explicit carry law. The digit zero has frequency in $[0.50754291, 0.50754579]$. This disproves the equidistribution assertion in Bailey–Crandall's Conjecture 5.3.
- **Over the primes the picture changes:** $\sum_p 1/(2^p-1)$ is normal in base two.
- **Pisot bases:** For every Pisot base $\beta>1$, including integer bases, $E(\beta)=\sum_{n\ge1}1/(\beta^n-1)$ is normal in base $\beta$ exactly when $\beta$ is not a power of two. In particular, $E(10)$ is normal in base ten. Shifted-prime sums $\sum_p 1/(\beta^{p+s}-1)$ lie outside $\mathbb Q(\beta)$ and are normal exactly when $s=0$.
- **Fibonacci and Lucas sums:** In the golden base, $\sum_{n\ge1}1/F_n$, $\sum_p 1/F_p$ and $\sum_p 1/L_p$ are normal. The last two do not lie in $\mathbb Q(\sqrt5)$.
- **Multiplicative coefficients:** For integers $a,B\ge2$ and $g(n)=\prod_p G(v_p(n))$ with nonnegative integer values, $G(0)=1$, $G(1)=a$ and $G(v)\le K^v$ for a fixed $K$, $\sum_n g(n)B^{-n}$ is normal in base $B$ exactly when $a$ and $B$ are multiplicatively independent.
- **Number fields:** The paper classifies normality of ideal Lambert series over every number field. It also locates a normality threshold for prime-factor profiles at scale $\sqrt{\log\log n}$.
- **Representations $m=n+w(n)$:** For additive $w$ with $w(p)=1$, the number of representations has a Poisson(1) limit. For $n+\omega(n)$ this proves the linear repeated-value asymptotics conjectured by Erdős, Pomerance and Sárközy and determines the constants.
- **Equal prime-factor counts:** For every fixed $b\ge1$, $|\lbrace n\le x:\omega(n)=\omega(n+b)\rbrace|\sim x/(2\sqrt{\pi\log\log x})$.
- **Erdős Problem 257:** If $A$ is infinite and $\sum_{a\in A}1/(2^a-1)$ is rational, then both $\sum_{a\in A}1/a$ and $\sum_{n\notin A}1/n$ diverge.

**Method.** Most proofs model counts of prime divisors at nearby integers by independent Poisson variables. Carrying turns this model into the digit law of $E(2)$; the same counts without carries give the representation law. Both use a quantitative two-point correlation estimate. It is proved in an appendix following the `openai/math` collection, and its Lean proof is ported from there.

Precise hypotheses and ranges are stated in the paper.

## What is not claimed

- No effective rate of convergence is given for the binary digits of $E(2)$.
- For the fixed number $E(2)$, the paper proves neither normality in an integer base multiplicatively independent of two nor transcendence. The base-ten result concerns $E(10)$, a different number.
- Normality in a nonintegral Pisot base means genericity of the greedy expansion for the Parry measure.

## Formal verification

- **What is verified:** All theorems, propositions and corollaries of the main text are verified in Lean 4, and all 67 entries of Appendix H are covered. The Lean package and namespace are `LambertDigits`, with entry points `LambertDigits.Paper` and `LambertDigits.PaperAudit`.
- **Axioms:** Every paper statement depends only on the standard axioms `propext`, `Quot.sound` and `Classical.choice`.
- **Scope details:** For Theorem F.27 and Lemma F.29 the formalization includes algorithms that approximate the conjugates and compute rational Gibbs and mixing constants from a coded minimal polynomial. As in Theorem F.19, the scale threshold is relative to data on the active primes.
- **Not formalized:** the remarks on subsum value sets and entropy (Remarks 9.11 and 9.9).
- **Details:** Build status, transitive axiom checks and source inventories are recorded in [VERIFICATION.md](lean/VERIFICATION.md).
- **Modules with explicit hypotheses:** Some modules record earlier conditional reductions with explicit hypotheses, for example a Tao–Teräväinen input or GRH. These hypotheses are ordinary propositions, not axioms. None of them occurs in the statement of any result of the paper; see `lean/verification/statement-types.txt` and `lean/verification/axioms.txt`.

## Reproduction

- **Lean:** Lean 4.34.1 and the Mathlib revision are pinned. A full build compiles about 7,500 modules and takes several hours. From `lean/`, run `lake exe cache get` and `lake build`. The cache supplies the pinned upstream dependencies; the repository contains its own proof sources, including the required ported third-party modules. See the [Lean README](lean/README.md) for resource settings and the full audit commands.
- **Paper:** With a full TeX Live installation including latexmk, run `python3 paper/build_paper.py` from the repository root. It builds the complete paper before the overview, so the overview's references into the complete paper resolve.
- **Numerical certificates and figures:** See the [certificate README](certificates/README.md). The scripts use only the Python standard library and were tested with Python 3.12.16.

## Third-party code

The formalization includes 1,466 modules from `openai/math` and 14 modules from PrimeNumberTheoremAnd (Kontorovich, Tao), both under Apache-2.0, with their licenses retained. The seven modules in [ThirdParty/StrongPNT](lean/LambertDigits/ThirdParty/StrongPNT/PROVENANCE.md) come from the Lean 4.34.1 compatibility port in `openai/math` (commit `3344da5`). That port adapts StrongPNT (`math-inc/strongpnt`, commit `2f5835c`), and the proofs are unchanged apart from module relocation. These modules are not covered by this repository's licenses. Further third-party material is listed in [NOTICE](NOTICE) and [THIRD_PARTY.md](lean/THIRD_PARTY.md).

## Authorship and AI assistance

This paper was prepared with substantial assistance from the AI systems Claude Fable 5.2 (Anthropic), GPT 6.2 Astra (OpenAI) and Gemini 4 Neon (Google DeepMind). They drafted most of the text, the proofs and the Lean formalization under the author's direction. The author takes full responsibility for the content.

## License and citation

- **Paper, TeX, PDFs and figures:** [CC BY 4.0](paper/LICENSE).
- **Original Lean code, scripts and documentation:** [Apache 2.0](LICENSE).

To cite the paper, use [CITATION.cff](CITATION.cff). Authorship of a dependency does not imply authorship or endorsement of this paper's results.
