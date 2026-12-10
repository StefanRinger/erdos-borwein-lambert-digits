#!/usr/bin/env python3
"""Exact certificates for the first fractional zero digit of two carry laws.

Only Python's standard library is used. Every probability operation uses
integers or Fraction; decimal endpoints are rounded outwards. No floating
point value enters any assertion. The recurrences and their error bounds
are proved in Appendix D of the paper.
"""

from fractions import Fraction
from math import factorial, isqrt
import argparse
import json

SCALE = 1 << 100
CUTOFF = 511


def exp_lower(x, last):
    assert last % 2 == 1
    return sum((Fraction((-x) ** k, factorial(k)) for k in range(last + 1)), Fraction())


def floor_fraction(x):
    return x.numerator // x.denominator


def ceil_fraction(x):
    return -((-x.numerator) // x.denominator)


def primes_up_to(n):
    sieve = bytearray(b"\x01") * (n + 1)
    sieve[:2] = b"\x00\x00"
    for p in range(2, isqrt(n) + 1):
        if sieve[p]:
            count = (n - p * p) // p + 1
            sieve[p * p:n + 1:p] = b"\x00" * count
    return [p for p in range(2, n + 1) if sieve[p]]


def odd(n):
    return n // (n & -n)


def lower_marks(cutoff=CUTOFF, small=2048, large=4_000_000, scale=SCALE):
    """Return coefficientwise lower masses for U=prod_p odd(V_p+1).

    Medium primes have only marks 1 and 3. Their product is accumulated
    first as a polynomial in the number of mark-3 factors, then multiplied
    into the small-prime law. This regrouping is legitimate because every
    convolution is positive and every division is rounded down.
    """
    ps = primes_up_to(large)
    masses = {1: scale}
    for p in ps:
        if p > small:
            break
        local = {1: scale * (p * p - 1) // (p * p)}
        v, power = 2, p ** 3
        while True:
            weight = scale * (p - 1) // power
            if not weight:
                break
            u = odd(v + 1)
            if u <= cutoff:
                local[u] = local.get(u, 0) + weight
            v += 1
            power *= p
        accum = {}
        for u, weight_u in masses.items():
            for v, weight_v in local.items():
                if u * v <= cutoff:
                    accum[u * v] = accum.get(u * v, 0) + weight_u * weight_v
        masses = {u: weight // scale for u, weight in accum.items() if weight >= scale}

    degree = 0
    while 3 ** (degree + 1) <= cutoff:
        degree += 1
    poly = [scale] + [0] * degree
    for p in ps:
        if p <= small:
            continue
        a = scale * (p * p - 1) // (p * p)
        b = scale * (p - 1) // (p ** 3)
        poly = [(a * poly[k] + (b * poly[k - 1] if k else 0)) // scale
                for k in range(degree + 1)]
    accum = {}
    for u, weight_u in masses.items():
        for k, weight_v in enumerate(poly):
            v = u * 3 ** k
            if v <= cutoff:
                accum[v] = accum.get(v, 0) + weight_u * weight_v
    masses = {u: weight // scale for u, weight in accum.items() if weight >= scale}
    return {u: weight * (large - 1) // large for u, weight in masses.items()}


def lower_column(marks, cutoff=CUTOFF, scale=SCALE):
    column = [floor_fraction(exp_lower(1, 49) * scale)]
    items = sorted(marks.items())
    for n in range(1, cutoff + 1):
        total = sum(u * weight * column[n - u] for u, weight in items if u <= n)
        column.append(total // (n * scale))
    assert sum(column) <= scale
    return column


def lower_carry(column, steps=56, scale=SCALE):
    cutoff = len(column) - 1
    carry = [scale] + [0] * cutoff
    column_items = [(y, weight) for y, weight in enumerate(column) if weight]
    for _ in range(steps):
        accum = [0] * (cutoff + 1)
        for c, weight_c in enumerate(carry):
            if weight_c:
                for y, weight_y in column_items:
                    accum[(c + y) // 2] += weight_c * weight_y
        carry = [weight // scale for weight in accum]
    return carry


def common_certificate(compound=True):
    marks = lower_marks() if compound else {1: SCALE}
    carry = lower_carry(lower_column(marks))
    even = Fraction(sum(carry[::2]), SCALE)
    odd_mass = Fraction(sum(carry[1::2]), SCALE)
    eps = Fraction(8, 2 ** 24) + Fraction(4, 7) ** 32
    bias_lo = even - eps - Fraction(1, 2)
    bias_hi = 1 - odd_mass + eps - Fraction(1, 2)
    el = exp_lower(2, 49)
    eu = el + Fraction(2 ** 50, factorial(50))
    products = [e * b for e in (el, eu) for b in (bias_lo, bias_hi)]
    lo, hi = Fraction(1, 2) + min(products), Fraction(1, 2) + max(products)
    expected = ((50754291, 50754579) if compound else (51400710, 51400725))
    assert lo >= Fraction(expected[0], 10 ** 8)
    assert hi <= Fraction(expected[1], 10 ** 8)
    return {
        "model": "divisor" if compound else "unmarked-common",
        "lower": decimal_out(lo, 8, False),
        "upper": decimal_out(hi, 8, True),
        "even_lower_numerator": even.numerator,
        "even_lower_denominator": even.denominator,
        "odd_lower_numerator": odd_mass.numerator,
        "odd_lower_denominator": odd_mass.denominator,
        "asserted_endpoints_verified": True,
    }


def decimal_out(value, digits, up):
    scale = 10 ** digits
    n = ceil_fraction(value * scale) if up else floor_fraction(value * scale)
    return f"{n // scale}.{n % scale:0{digits}d}"


def unmarked_certificate():
    f41, f32 = factorial(41), factorial(32)
    a = exp_lower(1, 41)
    numerator = a.numerator * (f41 // a.denominator)
    denominator = f41 * f32
    weights = [numerator * (f32 // factorial(k)) for k in range(33)]
    carry = [1] + [0] * 32
    for _ in range(59):
        accum = [0] * 33
        for c, weight_c in enumerate(carry):
            if weight_c:
                for k, weight in enumerate(weights):
                    accum[(c + k) // 2] += weight_c * weight
        carry = accum
    zero = sum(weight_c * weight for c, weight_c in enumerate(carry)
               for k, weight in enumerate(weights) if (c + k) % 2 == 0)
    lower = Fraction(zero, denominator ** 60)
    discarded = 1 - Fraction(sum(weights), denominator) ** 60
    eps = 4 * Fraction(57, 100) ** 60
    lo, hi = lower - eps, lower + discarded + eps
    assert lo >= Fraction(5140071734829, 10 ** 13)
    assert hi <= Fraction(5140071734830, 10 ** 13)
    return {
        "model": "unmarked-60",
        "lower": decimal_out(lo, 13, False),
        "upper": decimal_out(hi, 13, True),
        "asserted_endpoints_verified": True,
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--model", choices=("all", "divisor", "unmarked-common", "unmarked-60"), default="all")
    args = parser.parse_args()
    if args.model in ("all", "divisor"):
        print(json.dumps(common_certificate(True), indent=2), flush=True)
    if args.model in ("all", "unmarked-common"):
        print(json.dumps(common_certificate(False), indent=2), flush=True)
    if args.model in ("all", "unmarked-60"):
        print(json.dumps(unmarked_certificate(), indent=2), flush=True)


if __name__ == "__main__":
    main()
