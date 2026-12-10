# Exact numerical certificates

The four scripts use Python's standard library. Their certificate comparisons
use integers and `fractions.Fraction`; decimal interval endpoints are rounded
outwards. They reproduce the exact finite computations used by the paper,
with the scope below. All four recorded outputs were reproduced exactly;
the verification summary records the commands and hashes.

| Script | Purpose | Recorded result |
| --- | --- | --- |
| `certify_zero_digit.py` | Zero-digit probabilities for the marked divisor law and the unmarked Poisson law, Appendix D.1 | [Output](results/certify_zero_digit.txt) |
| `certify_elementary_bounds.py` | Rational carry and phase-separation constants, Appendix D | [Output](results/certify_elementary_bounds.json) |
| `certify_character_mass.py` | Unit-mark mass of the Gaussian ideal Lambert law, Corollary 9.15 | [Output](results/certify_character_mass.json) |
| `certify_carry_bounds.py` | Finite CRT checks for additive-shift extensions, plus supplementary rational carry-operator bounds | [Output](results/certify_carry_bounds.json) |

The supplementary operator bounds in the last script are not asserted as
sharp block-rate theorems in the paper.

## Reproduce the outputs

Run from the repository root:

```sh
python3 certificates/certify_zero_digit.py --model all > certificates/results/certify_zero_digit.txt
python3 certificates/certify_elementary_bounds.py > certificates/results/certify_elementary_bounds.json
python3 certificates/certify_character_mass.py > certificates/results/certify_character_mass.json
python3 certificates/certify_carry_bounds.py > certificates/results/certify_carry_bounds.json
```

The zero-digit output contains three consecutive JSON objects, so its filename
ends in `.txt`. Individual models can be selected with `--model divisor`,
`--model unmarked-common`, or `--model unmarked-60`.

## Meaning of the bounds

For the limiting law of the Erdős–Borwein constant, the zero-digit probability
lies in `[0.50754291, 0.50754579]`. The unmarked law has probability in
`[0.5140071734829, 0.5140071734830]`, using the 60-column certificate.
The paper proves that these model probabilities are the arithmetic natural
frequencies. The scripts do not give a rate at which finite digit samples
approach those frequencies.

The Gaussian certificate encloses the **unit-mark mass**, not a digit
frequency, in `[0.514719175679408100, 0.514719175682153270]`. Its default
prime cutoff is 5000. The elementary certificate checks, among other bounds,
the phase separation greater than `1/5` and the carry-mean bound `363/47 < 8`.
The analytic inequalities `e < 3` and `pi < 22/7` are the elementary facts
used in the printed proof; no numerical evaluation of an infinite Fourier
series is claimed.

## Figures

The three scripts under [paper/figures](../paper/figures/) reproduce the
generated figures and the histogram data:

```sh
python3 paper/figures/plot_hits.py
python3 paper/figures/plot_profile_threshold.py
python3 paper/figures/plot_regimes.py
```

The histogram counts every source `n <= 2*N` for target intervals `(N,2*N]`,
at `N = 10000` and `N = 1000000`. Its integer bins sum exactly to `N`.
The Poisson comparison and the profile figure are illustrations, not
certificates of an effective arithmetic convergence rate. The other diagrams
are drawn directly in the TeX source.

## License

The scripts are original code under [Apache 2.0](../LICENSE). The paper,
including its generated figure TeX and data, is under
[CC BY 4.0](../paper/LICENSE).
