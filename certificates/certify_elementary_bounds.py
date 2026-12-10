#!/usr/bin/env python3
"""Exact arithmetic for the short numerical inequalities in Appendix D.

This checks the rational constants used in the phase-separation proof.
The analytic facts e < 3 and pi < 22/7 are the standard elementary bounds
stated in that proof; this script does not approximate the infinite
Fourier series.  Run: python3 certificates/certify_elementary_bounds.py
"""

from fractions import Fraction as F
import json


def main():
    odd_square_sum_upper = F(1, 9) + F(1, 6)
    assert odd_square_sum_upper == F(5, 18)
    phase_product_lower = 1 - 2 * odd_square_sum_upper
    assert phase_product_lower == F(4, 9)
    assert -F(1, 4) * phase_product_lower == -F(1, 9)

    def local_majorant(x):
        return (1 - x) ** -3 - 3 * x * (1 - x)

    assert local_majorant(F(1, 2)) == F(29, 4)
    assert (local_majorant(F(1, 3)) - 1) / F(1, 3) ** 2 == F(123, 8)
    assert F(123, 8) * odd_square_sum_upper == F(205, 48)
    assert F(205, 48) < 5
    mark_moment_upper = F(29, 4) * 3 ** 5
    assert mark_moment_upper < 1762
    phase_error_upper = 4 * F(22, 7) * 1762 / 2 ** 20
    assert phase_error_upper < F(1, 45)
    assert F(2, 9) - F(1, 45) == F(1, 5)

    # Bounds used before the finite carry coupling in D.1.
    square_sum_upper = F(1, 4) + F(1, 9) + F(1, 16) + F(1, 4)
    assert square_sum_upper == F(97, 144)
    assert F(11, 4) ** 2 * F(48, 47) == F(363, 47) < 8
    assert F(1, 1) / (1 - F(1, 48)) == F(48, 47)

    print(json.dumps({
        "all_exact_assertions_passed": True,
        "odd_square_sum_upper": str(odd_square_sum_upper),
        "phase_product_lower": str(phase_product_lower),
        "mark_moment_upper": str(mark_moment_upper),
        "phase_error_upper": str(phase_error_upper),
        "phase_separation_strictly_greater_than": "1/5",
        "carry_mean_upper": "363/47 < 8",
    }, indent=2))


if __name__ == "__main__":
    main()
