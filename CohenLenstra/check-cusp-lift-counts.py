"""Count short order-p^e roots and their order-p^j targets on X <= d <= 2X.

Uses Hough's Proposition 4.1 for square-free d = 2 mod 4. No PARI dependency.
The root annulus is [X^theta, b X^theta], theta=1/(p^e-1). The target interval is the one
proved in ShortLiftFrequency.md. All membership tests use integer arithmetic.
"""

import argparse
from fractions import Fraction
from functools import lru_cache
from math import gcd, isqrt


def floor_root(value, exponent):
    low, high = 0, 1 << ((value.bit_length() + exponent - 1) // exponent)
    while high - low > 1:
        mid = (low + high) // 2
        if mid**exponent <= value:
            low = mid
        else:
            high = mid
    return high if high**exponent <= value else low


def squarefree_window(x):
    first_d = x + (2-x) % 4
    flags = bytearray([1]) * (1+(2*x-first_d)//4)
    for j in range(3, isqrt(2*x)+1, 2):
        square = j*j
        first = (-first_d*pow(4, -1, square)) % square
        if first < len(flags):
            flags[first::square] = bytes(1 + (len(flags)-1-first)//square)
    return flags


@lru_cache(maxsize=None)
def unit_square_roots(t):
    modulus = t*t
    roots = {}
    for r in range(modulus):
        if gcd(r, t) == 1:
            roots.setdefault(r*r % modulus, []).append(r)
    return roots


def ideal_pairs(x, flags, order, low_norm, high_norm):
    """Yield (d, ramified norm, split norm, u, t) for each conjugate pair."""
    max_ell = floor_root(high_norm**order // x, order-1)
    for ell in range(1, max_ell+1):
        if any(ell % (p*p) == 0 for p in range(2, isqrt(ell)+1)):
            continue
        for s in range(max(1, (low_norm+ell-1)//ell), high_norm//ell+1):
            if gcd(s, ell) != 1:
                continue
            h = ell * s**order
            for t in range(1, isqrt(h//x)+1):
                if gcd(t, ell*s) != 1:
                    continue
                modulus = t*t
                high = isqrt(h-x*modulus)//ell
                diff = h-2*x*modulus
                low = isqrt(diff-1)//ell+1 if diff > 0 else 1
                if high < low:
                    continue
                # ell*s^order = ell^2*u^2 + d*t^2 with gcd(ell*s*u,t)=1.
                residue = pow(s, order, modulus)*pow(ell, -1, modulus) % modulus
                for r in unit_square_roots(t).get(residue, ()):
                    for u in range(low + (r-low) % modulus, high+1, modulus):
                        d = (h - (ell*u)**2) // modulus
                        if d % 4 == 2 and flags[(d-x)//4]:
                            yield d, ell, s, u, t


def ideal_key(d, ell, s, u, t, exponent):
    """Identify an ideal and its conjugate by the norm and middle residue."""
    norm = ell*s**exponent
    middle = ell*u*pow(t, -1, norm) % norm
    assert (middle*middle+d) % norm == 0
    return d, norm, min(middle, (-middle) % norm)


def scaled_upper(x, exponent, factor):
    q = exponent.denominator
    return floor_root(x**exponent.numerator * factor.numerator**q // factor.denominator**q, q)


def power_lower(x, exponent):
    return floor_root(x**exponent.numerator-1, exponent.denominator)+1


def census(x, width, prime, depth, layer):
    m, k, q = prime**(depth-layer), prime**depth, prime**layer
    theta = Fraction(1, k-1)
    intervals = {}
    for j in range(layer, depth+1):
        order = prime**j
        power = k//order
        lower_exponent = (power-1+(k-power)*theta)/(k-1)
        low = power_lower(x, lower_exponent)
        high = scaled_upper(x, power*theta, width**power)
        if low <= 1 or high**(2*(order//q)) >= x or high**(order//prime) >= x:
            raise ValueError("Increase X or narrow b so the powers are uniquely reduced and have exact order.")
        intervals[order] = low, high
    root_low, root_high = intervals[k]
    target_low, target_high = intervals[q]
    flags = squarefree_window(x)
    marked = set()
    counts = {}
    for j in range(depth, layer, -1):
        order = prime**j
        images = set()
        for d, ell, s, u, t in ideal_pairs(x, flags, order, *intervals[order]):
            key = ideal_key(d, ell, s, u, t, order//q)
            assert target_low <= key[1] <= target_high
            assert key not in images, ("two short roots", key)
            images.add(key)
        assert marked <= images, "some higher roots have no intermediate target"
        marked = images
        counts[order] = 2*len(images)
    numerator = counts[k]
    denominator = 0
    for d, ell, s, u, t in ideal_pairs(x, flags, q, target_low, target_high):
        denominator += 2
        marked.discard(ideal_key(d, ell, s, u, t, 1))
    assert not marked, "some computed cubes were absent from the independent target census"
    estimate = float((width-1)/width**m) * x**(-float((m-1)*theta))
    ratio = numerator / denominator if denominator else float("nan")
    counts[q] = denominator
    print(f"p={prime} e={depth} j={layer} X={x} b={width} norms={root_low}..{root_high} targets={target_low}..{target_high} "
          f"rooted={numerator} targets_total={denominator} fraction={ratio:.8f} "
          f"fraction/asymptotic={ratio/estimate:.5f}")
    if depth-layer > 1:
        print(f"nested class counts by order {counts}")
    return numerator, denominator


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("X", type=int, nargs="+")
    parser.add_argument("--width", type=Fraction, default=Fraction(5, 4))
    parser.add_argument("--prime", type=int, default=3)
    parser.add_argument("--depth", type=int, default=2)
    parser.add_argument("--layer", type=int, default=1)
    args = parser.parse_args()
    if args.width <= 1 or min(args.X) < 2:
        parser.error("X must be at least two and width greater than one")
    p = args.prime
    if p < 3 or p % 2 == 0 or any(p % j == 0 for j in range(3,isqrt(p)+1,2)):
        parser.error("prime must be an odd prime")
    if not 1 <= args.layer < args.depth:
        parser.error("layer must satisfy 1 <= layer < depth")
    for x in args.X:
        census(x, args.width, args.prime, args.depth, args.layer)
