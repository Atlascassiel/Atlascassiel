"""Check finite Fourier energies and rank recovery with rigorous integer error bounds."""

from fractions import Fraction
from functools import lru_cache
from math import gcd, isqrt
from pathlib import Path
from runpy import run_path
import sys


SCALE = 1 << 128
counts = run_path(str(Path(__file__).with_name("check-cubic-collision-windows.py")))


def ceil_div(n, d):
    return -(-n // d)


def ceil_sqrt(n):
    root = isqrt(n)
    return root + (root * root < n)


def multiply(a, b):
    """Fixed-point complex multiplication, with Euclidean rounding error below 2 units."""
    return ((a[0] * b[0] - a[1] * b[1]) // SCALE,
            (a[0] * b[1] + a[1] * b[0]) // SCALE)


@lru_cache(maxsize=None)
def stage_roots(length):
    """Centers for exp(-2πij/length) and a common radius in fixed-point units."""
    if length == 2:
        return [(SCALE, 0)], 0
    lo, hi = 0, 0  # cos(2π/4)
    slo, shi = SCALE, SCALE
    order = 4
    while order < length:
        slo, shi = (isqrt((SCALE - hi) * (SCALE // 2)),
                    ceil_sqrt((SCALE - lo) * (SCALE // 2)))
        lo, hi = (isqrt((SCALE + lo) * (SCALE // 2)),
                  ceil_sqrt((SCALE + hi) * (SCALE // 2)))
        order *= 2
    root = (lo, -slo)
    radius = hi - lo + shi - slo
    powers = [(SCALE, 0)]
    for _ in range(1, length // 2):
        prev = powers[-1]
        assert prev[0]**2 + prev[1]**2 <= 4 * SCALE**2
        powers.append(multiply(prev, root))
    # At each multiplication, error grows by at most 2*radius+2 units.
    return powers, (len(powers) - 1) * (2 * radius + 2)


def transform(values, error=0, inverse=False):
    """Radix-two DFT. Return centers and a certified Euclidean radius for every entry."""
    n = len(values)
    assert n >= 2 and n & (n - 1) == 0
    out = list(values)
    j = 0
    for i in range(1, n):
        bit = n // 2
        while j & bit:
            j ^= bit
            bit //= 2
        j ^= bit
        if i < j:
            out[i], out[j] = out[j], out[i]
    length = 2
    while length <= n:
        roots, root_error = stage_roots(length)
        max_input = max(abs(a) + abs(b) for a, b in out)
        for start in range(0, n, length):
            for offset, (wr, wi) in enumerate(roots):
                i = start + offset
                j = i + length // 2
                ur, ui = out[i]
                vr, vi = multiply(out[j], (wr, -wi if inverse else wi))
                out[i] = (ur + vr, ui + vi)
                out[j] = (ur - vr, ui - vi)
        error = 2 * error + ceil_div(max_input * root_error, SCALE) + 2
        length *= 2
    if inverse:
        out = [(a // n, b // n) for a, b in out]
        error = ceil_div(error, n) + 2
    return out, error


def rational_arcs(n, qmax, width):
    """Use integer comparisons for distance to the nearest reduced rational a/q."""
    arcs = bytearray(n)
    for q in range(1, qmax + 1):
        for a in range(q):
            if gcd(a, q) != 1:
                continue
            low = ceil_div(n * a - q * width, q)
            high = (n * a + q * width) // q
            for j in range(low, high + 1):
                arcs[j % n] = 1
    assert all(arcs[j] == arcs[-j % n] for j in range(n))
    return arcs


def energy(values, error):
    """Closed bounds for the sum of squared magnitudes, in SCALE² units."""
    center = radius = 0
    for a, b in values:
        center += a*a + b*b
        radius += (2 * (abs(a) + abs(b)) + error) * error
    return max(0, center - radius), center + radius


def certified_decimal(interval, denominator, digits=6):
    low, high = ((2 * endpoint * 10**digits + denominator) // (2 * denominator)
                 for endpoint in interval)
    assert low == high
    return f"{low // 10**digits}.{low % 10**digits:0{digits}d}"


def rank_from_lines(lines):
    """Return the rank if 2*lines+1 is an integral nonnegative power of three."""
    if lines < 0:
        return None
    order = 2*lines + 1
    rank = 0
    while order % 3 == 0:
        order //= 3
        rank += 1
    return rank if order == 1 else None


COS_GRID = 1 << 16


def interpolated_cosine(numerator, denominator):
    """Center for cos(2π*numerator/denominator), from a dyadic grid."""
    half, _ = stage_roots(COS_GRID)
    left, part = divmod((numerator % denominator)*COS_GRID, denominator)

    def value(j):
        j %= COS_GRID
        return half[j][0] if j < COS_GRID//2 else -half[j-COS_GRID//2][0]

    return (value(left)*(denominator-part) + value(left+1)*part) // denominator


def smooth_level(reconstructed, radius, n, modulus, exact_count, squared_error_lo):
    """Enclose the averaged Fejér filter and compare it with the true rank tail."""
    _, grid_radius = stage_roots(COS_GRID)
    # Linear interpolation costs max |cos''|/(8*grid²), and 2π < 8.
    cosine_error = grid_radius + ceil_div(8*SCALE, COS_GRID**2) + 1 + 8*radius
    total = 0
    for a, _ in reconstructed:
        shifted = a + 2*SCALE  # 2R+2 in fixed-point units
        acc = modulus*SCALE
        for w in range(1, modulus):
            c = interpolated_cosine(w*shifted, modulus*SCALE)
            acc += 2*(modulus-w)*c
        total += acc // modulus**2
    total_radius = n*(cosine_error+1)
    # At an integer the exact filter is 0 or 1 and its derivative vanishes.
    # Certify a stricter bound than π²/3 using 3 < π and the lower energy enclosure.
    difference = abs(total-exact_count*SCALE)
    assert (difference+total_radius)*SCALE <= 3*squared_error_lo
    probability = certified_decimal((total-total_radius,total+total_radius), n*SCALE)
    return f"{modulus}:{exact_count}/{n}:{probability}"


def verify(n, qmax, width, reference):
    fundamental, marks, _ = counts["coefficient_counts"](n, 2*n, ())
    # There is exactly one d in the dyadic interval in each residue modulo n.
    ds = [2*n, *range(n+1, 2*n)]
    mask = [fundamental[d] for d in ds]
    lines = [marks.get(d, 0) for d in ds]
    if reference:
        actual = "".join(chr(65 + marks.get(d, 0)) if fundamental[d] else "."
                         for d in range(n+1, 2*n+1))
        assert actual == reference[n]
    fields, total = sum(mask), sum(lines)
    pairs = sum(x*(x-1) for x in lines)
    assert all(not m or f for m, f in zip(lines, mask))
    centered = [2*m-f for m, f in zip(lines, mask)]
    assert sum(t*t for t in centered) == 4*pairs + fields
    M, em = transform([(2*m*SCALE, 0) for m in lines])
    F, ef = transform([(f*SCALE, 0) for f in mask])
    arcs = rational_arcs(n, qmax, width)
    G = [(a-c, b-d) for (a,b), (c,d) in zip(M,F)]
    lo, hi = energy(G, em + ef)
    assert lo <= n*(4*pairs+fields)*SCALE**2 <= hi
    major_g = energy((v for j,v in enumerate(G) if arcs[j]), em + ef)
    minor_f = energy((v for j,v in enumerate(F) if not arcs[j]), ef)
    major_m = energy((v for j,v in enumerate(M) if arcs[j]), em)
    minor_m = energy((v for j,v in enumerate(M) if not arcs[j]), em)
    reco, er = transform([(0,0) if arcs[j] else v for j,v in enumerate(M)], em, inverse=True)
    lo, hi = energy(((a-t*SCALE, b) for (a,b),t in zip(reco,centered)), er)
    assert n*lo <= major_g[1]+minor_f[1] and n*hi >= major_g[0]+minor_f[0]
    exact, wrong, undecided = 0, 0, 0
    sign_errors = invalid_counts = wrong_valid_ranks = 0
    tail_counts = {3: 0, 9: 0, 27: 0}
    for (a,b), f, m in zip(reco,mask,lines):
        assert abs(b) <= er  # Symmetric frequencies give a real reconstruction.
        if not f:
            continue
        true_rank = rank_from_lines(m)
        assert true_rank is not None
        for modulus in tail_counts:
            tail_counts[modulus] += (2*m+1) % modulus == 0
        distance = abs(a - (2*m-1)*SCALE)
        rounded = (a + 2*SCALE) // (2*SCALE)
        assert abs(a - (2*rounded-1)*SCALE) + er < SCALE
        recovered_rank = rank_from_lines(rounded)
        if recovered_rank is None:
            invalid_counts += 1
        elif recovered_rank != true_rank:
            wrong_valid_ranks += 1
        if distance + er < SCALE:
            exact += 1
        elif distance - er > SCALE:
            wrong += 1
        else:
            undecided += 1
        assert abs(a) > er  # Certify the sign before counting.
        sign_errors += ((a < 0) != (m == 0))
    assert exact + wrong + undecided == fields
    assert invalid_counts + wrong_valid_ranks == wrong
    assert wrong*SCALE**2 <= hi
    print(f"X={n} Q={qmax} B={width} bins={sum(arcs)} fields={fields} marks={total} "
          f"ordered_pairs={pairs} rank_read={exact} wrong={wrong} undecided={undecided} "
          f"wrong_valid_ranks={wrong_valid_ranks} invalid_counts={invalid_counts} "
          f"sign_errors={sign_errors} radius_below_2^-60={er*(1<<60)<SCALE} "
          f"major_energy_per_field={certified_decimal(major_m,4*n*fields*SCALE**2)} "
          f"minor_energy_per_field={certified_decimal(minor_m,4*n*fields*SCALE**2)}")
    assert er*(1<<60) < SCALE
    filtered = [smooth_level(reco, er, n, L, count, lo) for L,count in tail_counts.items()]
    print("smooth tails (modulus:fields/integers:filter mean) " + " ".join(filtered))
    return wrong, sign_errors


if __name__ == "__main__":
    reference = {}
    if len(sys.argv) > 1:
        for row in Path(sys.argv[1]).read_text(encoding="utf-8-sig").splitlines():
            n, values = row.split("|", 1)
            assert int(n) not in reference and len(values) == int(n)
            reference[int(n)] = values
        assert set(reference) == {1024,4096,16384,65536}
    q, b = Fraction(1,32), Fraction(1,64)
    assert 2*Fraction(5,6)-1+Fraction(26,3)*q+3*b == Fraction(63,64)
    assert 2*Fraction(18,23)-1+Fraction(218,23)*q+3*b < Fraction(63,64)
    # Larger illustrative Q,B values exercise many Farey denominators at these cutoffs.
    for params in [(1024,4,1),(4096,8,1),(16384,14,2),(65536,24,3)]:
        verify(*params, reference)
    wrong, _ = verify(4096, 32, 3, reference)
    assert wrong > 0  # Negative control with a deliberately wider set of removed bins.
    if reference:
        print("PASS independent Gauss composition at all four cutoffs")
    print("PASS exact pair identity, certified spectral energies and rank/sign comparisons")
