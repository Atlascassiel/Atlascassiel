"""Count exact and nearby Hessian discriminants using integer arithmetic."""

from bisect import bisect_right
from collections import defaultdict
from fractions import Fraction
from math import gcd, isqrt


def negative_fundamentals(limit):
    squarefree = bytearray(b"\x01") * (limit + 1)
    for n in range(2, isqrt(limit) + 1):
        if squarefree[n]:
            square = n * n
            squarefree[square::square] = bytes(limit // square)
    return bytearray(
        bool((d % 4 == 3 and squarefree[d]) or
             (d % 4 == 0 and d // 4 % 4 in (1, 2) and squarefree[d // 4]))
        for d in range(limit + 1)
    )


def coefficient_counts(low, high, height_cutoffs):
    fundamental = negative_fundamentals(high)
    full = defaultdict(int)
    kept = {T: defaultdict(int) for T in height_cutoffs}
    for a in range(2, isqrt(high // 3) + 1):
        for A in range(1, isqrt((4 * a**3) // low) + 1):
            bound = isqrt(a) + A // 2 + 2
            for B in range(-bound, bound + 1):
                C, rem = divmod(B*B - a, A)
                if rem:
                    continue
                base = B * C
                # 0 < b = B*C-A*E < a.
                for E in range((base-a) // A + 1, (base-1) // A + 1):
                    b = base - A*E
                    c = C*C - B*E
                    d = 4*a*c - b*b
                    if c <= a or d <= low or d > high or not fundamental[d]:
                        continue
                    assert gcd(A, B) == gcd(a, d)
                    full[d] += 1
                    for T, counts in kept.items():
                        if d <= 4 * (T * a)**2:
                            counts[d] += 1
    return fundamental, full, kept


def nearby(full, low, high, length, modulus):
    by_residue = defaultdict(list)
    for d in sorted(full):
        by_residue[d % modulus].append(d)
    count = 0
    for values in by_residue.values():
        prefix = [0]
        for d in values:
            prefix.append(prefix[-1] + full[d])
        for i, d in enumerate(values):
            if low < d <= high:
                upper = bisect_right(values, d + length)
                count += full[d] * (prefix[upper] - prefix[i+1])
    return count


def verify_neighbor_errors(fundamental, full, X, H, q):
    groups = defaultdict(list)
    for d in range(X+1, 2*X+H+1):
        if fundamental[d]:
            groups[d % q].append(d)
    checked, empty = 0, 0
    for fields in groups.values():
        prefix = [0]
        for d in fields:
            prefix.append(prefix[-1] + full.get(d, 0))
        for i, d in enumerate(fields):
            if d > 2*X:
                break
            j = bisect_right(fields, d+H)
            n = j-i-1
            if not n:
                empty += 1
                continue
            total = prefix[j] - prefix[i+1]
            m = full.get(d, 0)
            twice_offset = 2*total - n
            # Clear denominators in the absolute and squared error comparisons.
            absolute = 2*abs(m*n-total) - n*(2*m-1+2*(m==0))
            assert abs(absolute) <= abs(twice_offset)
            square = 4*(m*n-total)**2 - n*n*(4*m*(m-1)+1)
            assert square == twice_offset * (twice_offset-2*n*(2*m-1))
            checked += 1
    print(f"  neighbor tests modulus={q}, verified={checked}, empty windows={empty}")
    assert checked + empty == sum(fundamental[X+1:2*X+1])


def census(X, short_check=False):
    # Use floor(X^(4/5)), including a check on either side of the root.
    H = int(X**0.8)
    while (H+1)**5 <= X**4:
        H += 1
    while H**5 > X**4:
        H -= 1
    fundamental, full, kept = coefficient_counts(X, 2*X+H, (2, 4, 16))
    fields = sum(fundamental[X+1:2*X+1])
    occupied = {d: m for d, m in full.items() if d <= 2*X}
    marks = sum(occupied.values())
    exact = sum(m * (m-1) for m in occupied.values())
    print(f"X={X} H={H} fields={fields} lines={marks} "
          f"ordered distinct equal-discriminant pairs={exact}")
    for T, counts in kept.items():
        missed = sum(m >= 2 and counts.get(d, 0) < 2 for d, m in occupied.items())
        removed = sum(m-counts.get(d, 0) for d, m in occupied.items())
        assert 3 * missed <= removed
        print(f"  height={T} rank-two-or-higher fields missed={missed}, removed lines={removed}")
    for q in (1, 16, 64, 576, 14400):
        observed = nearby(full, X, 2*X, H, q)
        if short_check:
            direct = sum(m * full.get(d + h, 0) for d, m in occupied.items()
                         for h in range(q, H+1, q))
            assert direct == observed
        print(f"  modulus={q} positive-shift marked pairs={observed}")
    for q in (16, 576):
        verify_neighbor_errors(fundamental, full, X, H, q)
    return fields, marks, exact


if __name__ == "__main__":
    beta, window = Fraction(1, 200), Fraction(4, 5)
    cubic_error, conductor_cost = Fraction(18, 23), Fraction(20, 23)
    secondary = Fraction(5, 6)
    assert 4 * (1-secondary) == 4 * (cubic_error-secondary) + conductor_cost == Fraction(2, 3)
    assert (1 + Fraction(2, 3)) * beta + secondary - 1 == -Fraction(19, 120)
    assert (1 + conductor_cost) * beta + cubic_error - window == -Fraction(37, 4600)
    # PARI independently counts these fields, lines and unordered pairs.
    assert census(4000, True) == (1213, 444, 36)
    assert census(24000, True) == (7292, 2909, 756)
    census(250000)
    print("PASS cubic discriminant collision windows and equal-discriminant controls")
