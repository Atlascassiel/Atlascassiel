"""Check common prime factors in pairs of order-three lines of quadratic class groups."""

import argparse
from collections import Counter
from itertools import combinations
import json
from math import gcd
from pathlib import Path
import runpy


ROOT = Path(__file__).resolve().parent
forms = runpy.run_path(str(ROOT / "check-norm-squareclasses.py"))
ideals = runpy.run_path(str(ROOT / "check-small-ideal-classes.py"))
fundamentals = forms["negative_fundamentals"]
marked_forms = forms["marked_forms"]
power_witness = ideals["power_witness"]
pari_groups = ideals["pari_groups"]
primes = ideals["primes"]


def generator(d, form):
    a, middle = form
    u = d % 2
    v = (d+u*u) // 4
    t, remainder = divmod(middle-u, 2)
    assert remainder == 0
    witness = power_witness(d, u, v, (a, t % a), 3)
    assert witness is not None
    x, y = witness
    trace = abs(2*x+u*y)
    assert trace > 0 and y > 0 and trace*trace+d*y*y == 4*a**3
    return a, middle, trace, y


def local_factors(d, a, b, x, u, y, z, m, n):
    ramified = minus = plus = 1
    common = gcd(a, b)
    f_minus, f_plus = n*x-m*u, n*x+m*u
    for p in primes(common):
        if p == 2:
            continue
        part = p
        while common % (part*p) == 0:
            part *= p
        if d % p == 0:
            assert part == p and d % (p*p) != 0
            assert x % (p*p) == u % (p*p) == 0
            assert y % p == z % p == 0 and gcd((y//p)*(z//p),p) == 1
            ramified *= p
        else:
            assert gcd(p,x*u*y*z*m*n) == 1
            assert (f_minus % p == 0) != (f_plus % p == 0)
            if f_minus % p == 0:
                assert f_minus % part**3 == 0
                minus *= part
            else:
                assert f_plus % part**3 == 0
                plus *= part
    odd_common = common
    while odd_common % 2 == 0:
        odd_common //= 2
    assert ramified*minus*plus == odd_common
    return ramified, minus, plus


def check_pair(d, first, second):
    a, _, x, y = first
    b, _, u, z = second
    t = gcd(y, z)
    m, n = y//t, z//t
    r, minus, plus = local_factors(d, a, b, x, u, y, z, m, n)
    assert t % r == 0 and gcd(r*minus*plus, m*n) == 1
    for sign, s in [(-1, minus), (1, plus)]:
        left, right = n*x+sign*m*u, n*x-sign*m*u
        assert left and right
        F, rem1 = divmod(left, r*r*s**3)
        G, rem2 = divmod(right, r)
        assert rem1 == rem2 == 0
        A, B = a//(r*s), b//(r*s)
        assert F*G == 4*(n*n*A**3-m*m*B**3)
        coefficient = r*s**3
        assert (coefficient*F*F-4*n*n*A**3) % m == 0
        assert (coefficient*F*F-4*m*m*B**3) % n == 0
        assert (left+right, left-right) == (2*n*x, 2*sign*m*u)
        # The product with the appropriate conjugate has integral quadratic coordinates.
        cross_trace = x*u-sign*d*y*z
        denominator = 2*(r*s)**3
        trace, trace_remainder = divmod(cross_trace, denominator)
        coordinate, coord_remainder = divmod(t*left, denominator)
        product_norm = a*b//(r*s)**2
        assert trace_remainder == coord_remainder == 0 and coordinate != 0
        assert trace*trace+d*coordinate*coordinate == 4*product_norm**3
        assert 2*r*coordinate == t*F
    return r, minus, plus, t


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--min-power", type=int, default=10)
    parser.add_argument("--max-power", type=int, default=16)
    parser.add_argument("--gp", help="certify the full class group and check every mark count separately")
    args = parser.parse_args()
    if not 2 <= args.min_power <= args.max_power:
        parser.error("require 2 <= min-power <= max-power")
    limit = 2**(args.max_power+1)
    fundamental = fundamentals(limit)
    ds = [d for d in range(2**args.min_power+1, limit+1) if fundamental[d]]
    reference = pari_groups(args.gp, ds) if args.gp else {}
    intervals, examples, totals = {}, {}, Counter()
    for k in range(args.min_power, args.max_power+1):
        X = 2**k
        by_field = marked_forms(X, 2*X, fundamental)
        row = Counter()
        for d in range(X+1, 2*X+1):
            if not fundamental[d]:
                continue
            row["fields"] += 1
            labels = sorted(by_field.get(d, []))
            assert len(set(labels)) == len(labels)
            if reference:
                assert 2*len(labels)+1 == 3**len(reference[d][1].get(3, []))
            if len(labels) < 2:
                continue
            row["fields_with_independent_lines"] += 1
            gens = [generator(d, form) for form in labels]
            for first, second in combinations(gens, 2):
                r, minus, plus, t = check_pair(d, first, second)
                scale = r*r*max(minus, plus)
                a, b = first[0], second[0]
                row["unordered_pairs"] += 1
                row["common_odd_ramification"] += r > 1
                row["common_odd_split_part"] += max(minus, plus) > 1
                row["both_split_orientations_present"] += min(minus, plus) > 1
                row["threshold_at_one_quarter"] += scale**4 > X
                row["threshold_at_three_tenths"] += scale**10 > X**3
                beyond = (a*b)**6 > X**5
                if beyond and scale**4 > X:
                    row["quarter_and_beyond_previous_norm_cutoff"] += 1
                    kind = "mixed" if r>1 and max(minus,plus)>1 else "ramified" if r>1 else "split"
                    examples.setdefault(kind, {"X":X,"D":-d,"first_a_middle_trace_y":first,
                                               "second_a_middle_trace_y":second,"r":r,"s_minus":minus,
                                               "s_plus":plus,"t":t,"U":scale})
                s = max(minus, plus)
                trace_scale_cut = (r*s)**60*t**40 > X**11 and (r*s*s*t**3)**60 > X**31
                row["two_thresholds_with_margin_1_over_60"] += trace_scale_cut
                if beyond and scale**4 <= X and trace_scale_cut:
                    row["new_from_coordinate_gcd_and_beyond_both_prior_cutoffs"] += 1
                    examples.setdefault("coordinate_gcd", {
                        "X":X, "D":-d, "first_a_middle_trace_y":first, "second_a_middle_trace_y":second,
                        "r":r, "s_minus":minus, "s_plus":plus, "t":t, "U":scale})
                if beyond and scale**10 > X**3:
                    row["three_tenths_and_beyond_previous_norm_cutoff"] += 1
        intervals[X] = row
        totals.update(row)
    print(json.dumps({"lower_exclusive":2**args.min_power,"upper_inclusive":limit,
                      "pari_certified":len(reference),"totals":totals,"windows":intervals,
                      "examples_beyond_previous_norm_cutoff":examples}, indent=2))


if __name__ == "__main__":
    main()
