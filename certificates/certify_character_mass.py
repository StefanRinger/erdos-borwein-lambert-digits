#!/usr/bin/env python3
"""Exact rational certificate for the Gaussian unit-mark density.

The quantity is
 (4/pi**2) * sum_{k>=0} 2**(-(3**k-1))
           * product_{p == 3 (mod 4)} sum_{k>=0} p**(-2*(3**k-1)).

Finite sums and products use fractions.Fraction only.  Pi is enclosed by
Machin's formula and alternating arctangent sums.  The local omitted tails
are <= 2**(-241), respectively p**(-52)/(1-1/p); for primes > P the
logarithm of the product is <= 2/(3*P**3), and exp(z) <= 1/(1-z).
No floating point arithmetic enters either endpoint or the final tests.
Run: python3 certify_character_mass.py
"""
from fractions import Fraction as F
from decimal import Decimal, localcontext, ROUND_FLOOR, ROUND_CEILING
import argparse
import json
from math import isqrt


def primes_up_to(n):
    is_prime = bytearray(b'\x01') * (n + 1)
    is_prime[:2] = b'\x00\x00'
    for p in range(2, isqrt(n) + 1):
        if is_prime[p]:
            is_prime[p*p:n+1:p] = b'\x00' * ((n-p*p)//p + 1)
    return [p for p in range(2, n+1) if is_prime[p]]


def atan_bounds(q, n):
    """n terms of arctan(1/q); next term brackets the exact value."""
    value = sum((F((-1)**k, (2*k+1)*q**(2*k+1)) for k in range(n)), F(0))
    other = value + F((-1)**n, (2*n+1)*q**(2*n+1))
    return min(value, other), max(value, other)


def pi_bounds():
    a_lo, a_hi = atan_bounds(5, 70)
    b_lo, b_hi = atan_bounds(239, 20)
    return 16*a_lo-4*b_hi, 16*a_hi-4*b_lo


def certify(P=5000):
    assert P >= 3
    pi_lo, pi_hi = pi_bounds()
    two_lo = sum((F(1, 2**(3**k-1)) for k in range(5)), F(0))
    two_hi = two_lo + F(1, 2**241)
    product_lo = product_hi = F(1)
    used = []
    for p in primes_up_to(P):
        if p % 4 == 3:
            used.append(p)
            term = 1 + F(1, p**4) + F(1, p**16)
            remainder = F(1, p**52) / (1 - F(1, p))
            product_lo *= term
            product_hi *= term + remainder
    tail_log = F(2, 3*P**3)
    assert 0 < tail_log < 1
    lo = 4*two_lo*product_lo / pi_hi**2
    hi = 4*two_hi*product_hi / (pi_lo**2*(1-tail_log))
    assert lo < hi
    return lo, hi, len(used), tail_log


def decimal_bound(q, rounding, digits=18):
    with localcontext() as ctx:
        ctx.prec = max(60, digits+20)
        ctx.rounding = rounding
        return str((Decimal(q.numerator)/Decimal(q.denominator)).quantize(Decimal(1).scaleb(-digits)))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--prime-cutoff', type=int, default=5000)
    args = parser.parse_args()
    lo, hi, count, tail_log = certify(args.prime_cutoff)
    target_lo, target_hi = F(51471917, 100000000), F(51471918, 100000000)
    passed = target_lo < lo < hi < target_hi
    print(json.dumps({
        'prime_cutoff': args.prime_cutoff,
        'inert_primes_retained': count,
        'lower_rounded_outward': decimal_bound(lo, ROUND_FLOOR),
        'upper_rounded_outward': decimal_bound(hi, ROUND_CEILING),
        'product_log_tail_bound': str(tail_log),
        'certified_claim': '0.51471917 < pi_1_infinity < 0.51471918',
        'exact_rational_comparison_passed': passed,
    }, indent=2))
    if not passed:
        raise SystemExit('The requested eight-decimal enclosure is not certified at this cutoff.')


if __name__ == '__main__':
    main()
