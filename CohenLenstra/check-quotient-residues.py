"""Recover quadratic class-group types from totals of unramified extensions."""

from collections import Counter, defaultdict
from ast import literal_eval
from functools import cache
from itertools import combinations_with_replacement
from pathlib import Path
from runpy import run_path

from rankquotients import fundamental_count, subgroup_count, surjections


ROOT = Path(__file__).resolve().parent
pattern_checks = run_path(str(ROOT / "check-splitting-patterns.py"))
read_census = pattern_checks["read_census"]
partitions = pattern_checks["partitions"]


@cache
def transpose(shape):
    return tuple(sum(e >= j for e in shape) for j in range(1, max(shape, default=0)+1))


@cache
def extensions(p, source, target):
    return subgroup_count(p, source, target) if target else 1


def residue_prefix(source, target):
    a, b = transpose(source), transpose(target)
    return int(not b or (len(a) >= len(b) and a[:len(b)-1] == b[:-1]
                         and a[len(b)-1] >= b[-1]))


@cache
def residue_tests(target):
    if not target:
        return (((), 1), ((1,), -1))
    b = transpose(target)
    tests = [(target, 1)]
    if len(b) == 1 or b[-2] > b[-1]:
        tests.append((transpose(b[:-1] + (b[-1]+1,)), -1))
    tests.append((transpose(b + (1,)), -1))
    return tuple(tests)


def check_harmonic(p, raw, count):
    """Compare coefficients exactly in Z[z]/(z**p-1), including negative raw totals."""
    assert 0 <= count <= 2 and p > 2
    coefficients = Counter()
    coefficients[raw % p] += 1
    coefficients[(2-raw) % p] -= 1
    coefficients[2 % p] -= count-1
    coefficients[0] += count-1
    assert not any(coefficients.values())


def check_minimum(target):
    tests = residue_tests(target)
    witnesses = {shape for shape, coeff in tests if coeff < 0}
    if target:
        witnesses.add(())
    witnesses = sorted(witnesses)
    max_size = max(map(sum, [target] + witnesses))
    masks = set()
    for k in range(max_size+1):
        for h in partitions(k):
            masks.add(sum((residue_prefix(w, h) != residue_prefix(target, h)) << i
                          for i, w in enumerate(witnesses)))
    goal = (1 << len(witnesses)) - 1
    reached = {0}
    for size in range(1, len(witnesses)+1):
        reached = {u | v for u in reached for v in masks}
        if goal in reached:
            assert size == len([t for t, _ in tests if t])
            return size
    raise AssertionError(target)


def group_checks():
    cases = 0
    sources = [s for n in range(12) for s in partitions(n)]
    targets = [s for n in range(7) for s in partitions(n)]
    optimal = Counter(check_minimum(g) for g in targets)
    for p in (2, 3, 5, 7):
        for target in targets:
            tests = residue_tests(target)
            for source in sources:
                for h, _ in tests:
                    count = extensions(p, source, h)
                    assert count * surjections(p, h, h) == surjections(p, source, h)
                    assert count % p == residue_prefix(source, h)
                signed_residues = sum(sign*(extensions(p, source, h) % p) for h, sign in tests)
                assert signed_residues == int(source == target)
                if p > 2:
                    value = sum(sign*extensions(p, source, h) for h, sign in tests)
                    for second in (0, 1):
                        # A second base of a different type contributes 0 mod p.
                        # A copy of the target contributes 1 mod p.
                        check_harmonic(p, value+second, int(source == target)+second)
                if target:
                    cyclic_test = (target[0]+1,)
                    unique = extensions(p, source, target) == 1 and not extensions(p, source, cyclic_test)
                    assert unique == (source == target)
                cases += 1
    return cases, dict(sorted(optimal.items()))


def decoded_tails(total, p):
    tails = []
    while total:
        digit = 1+(total-1) % p
        tails.append(digit)
        total = (total-digit)//p
    return tuple(tails)


def repunit(p, r):
    return (p**r-1)//(p-1)


def rank_checks():
    cases = 0
    for p in (2, 3, 5, 7):
        for size in range(p+1):
            for ranks in combinations_with_replacement(range(6), size):
                total = sum(repunit(p, r) for r in ranks)
                tails = tuple(sum(r >= j for r in ranks) for j in range(1, max(ranks, default=0)+1))
                assert decoded_tails(total, p) == tails
                for threshold in range(1, 7):
                    assert (total >= repunit(p, threshold)) == (max(ranks, default=0) >= threshold)
                cases += 1
        assert (p+1)*repunit(p, 1) == repunit(p, 2) + p*repunit(p, 0)
    return cases


def cubic_bin(d):
    """Block 0 is 1..4. Block 1 is 5..12, then 13..20, and so on."""
    return (abs(d)+3)//8


def window_witnesses(fields, length, allowed):
    examples = []
    for offset in range(length):
        for start in range(1 + offset, 2000, length):
            entries = tuple(d for d in range(start, start+length) if -d in fields)
            if len(entries) > allowed:
                examples.append((start, entries))
                break
        else:
            raise AssertionError((length, offset))
    return examples


def finite_fields(fields, cubic, bound):
    fields = {d: s for d, s in fields.items() if -d <= bound}
    select = sorted(set(fields.values()) | {(), (1,), (1, 1, 1), (3, 1)})
    targets = {h for g in select for h, _ in residue_tests(g)}
    blocks_four, blocks_eight = defaultdict(list), defaultdict(list)
    for d in sorted(fields, reverse=True):
        blocks_four[(abs(d)-1)//4].append(d)
        blocks_eight[cubic_bin(d)].append(d)

    recovered = Counter()
    recover_cases = 0
    for ds in blocks_four.values():
        assert len(ds) <= 2
        totals = {h:sum(extensions(3, fields[d], h) for d in ds) for h in targets}
        assert totals[(1,)] == sum(cubic[d] for d in ds)
        check = Counter(fields[d] for d in ds)
        for g in select:
            raw = sum(coeff*totals[h] for h, coeff in residue_tests(g))
            atom = raw % 3
            assert atom == check[g]
            check_harmonic(3, raw, check[g])
            recovered[g] += atom
            recover_cases += 1
    assert +recovered == Counter(fields.values())

    direct, from_bins = Counter(map(len, fields.values())), Counter()
    ordinary_floor = 0
    for ds in blocks_four.values():
        ordinary_floor += sum(cubic[d] for d in ds)//3
    examples = {}
    for key, ds in blocks_eight.items():
        assert len(ds) <= 3
        total = sum(cubic[d] for d in ds)
        tails = decoded_tails(total, 3)
        ranks = [len(fields[d]) for d in ds]
        expected = tuple(sum(r >= j for r in ranks) for j in range(1, max(ranks, default=0)+1))
        assert expected == tails
        levels = (len(ds),) + tails + (0,)
        for r in range(len(levels)-1):
            from_bins[r] += levels[r]-levels[r+1]
        if tails and tails[0] == 3:
            examples.setdefault("three nontrivial", (key, tuple(ds), total, tails))
        if len(tails) >= 2 and tails[0] >= 2:
            examples.setdefault("two ranks present", (key, tuple(ds), total, tails))
    assert +from_bins == direct
    n, m = len(fields), sum(cubic[d] for d in fields)
    assert direct[0] == n-m+3*ordinary_floor
    print(f"X={bound} fields={n} cubic fields={m} rank counts={sorted(direct.items())}")
    print(f"  exact-type checks in nonempty four-discriminant blocks={recover_cases}, "
          f"sum of floor(cubics/3)={ordinary_floor}")
    print(f"  eight-discriminant blocks verified={cubic_bin(-bound)+1} examples={examples}")
    return fields


def ray_check(fields, path):
    bases, tests, windows, constructed = {}, set(), set(), 0
    complete = None
    for line in path.read_text(encoding="utf-8-sig").splitlines():
        tag, *row = line.split("|")
        if tag == "BASE":
            d, p = map(int, row[:2])
            assert (d, p) not in bases
            bases[d, p] = tuple(literal_eval(row[2]))
            if p == 3 and d in fields:
                assert fields[d] == bases[d, p]
        elif tag == "RAY":
            d, p, degree = map(int, row[:3])
            target, count = tuple(literal_eval(row[3])), int(row[4])
            assert (d, p, target) not in tests
            tests.add((d, p, target))
            assert p**sum(target) == degree and extensions(p, bases[d, p], target) == count
            constructed += count
        elif tag == "WINDOW":
            lo, hi, total = map(int, row[:3])
            ranks = literal_eval(row[3])
            assert (lo, hi) not in windows and hi-lo == 7 and lo % 8 == 5
            windows.add((lo, hi))
            assert fundamental_count(hi)-fundamental_count(lo-1) == len(ranks) <= 3
            tails = tuple(sum(r >= j for r in ranks) for j in range(1, max(ranks, default=0)+1))
            assert sum(repunit(3, r) for r in ranks) == total and decoded_tails(total, 3) == tails
        elif tag == "COMPLETE":
            complete = tuple(map(int, row))
        else:
            raise ValueError(line)
    assert complete == (len(bases), constructed, len(windows)) == (9, 24, 4)
    assert {p for _, p in bases} == {3, 5, 7}
    assert all((d, p, (1,)) in tests for d, p in bases)
    print(f"Checked {len(tests)} quotient counts, {constructed} explicit class fields, "
          f"{len(bases)} bases and {len(windows)} cubic windows")


def block_hist_check(path, fields, cubic):
    data, complete = defaultdict(dict), None
    for line in path.read_text(encoding="utf-8-sig").splitlines():
        tag, x, *row = line.split("|")
        x = int(x)
        if tag == "COMPLETE":
            complete = x
            continue
        assert tag in {"BLOCK4", "BLOCK8", "CUBICS"} and tag not in data[x]
        data[x][tag] = literal_eval(row[0])
    assert complete == max(data) and set(data) == {40_000, 1_000_000, 4_000_000}
    for x, rows in sorted(data.items()):
        four, eight, total = (rows[tag] for tag in ("BLOCK4", "BLOCK8", "CUBICS"))
        assert sum(four) == (x+3)//4 and sum(eight) == cubic_bin(-x)+1
        assert all(n >= 0 for counts in [four, eight] for n in counts)
        assert all(sum(s*n for s, n in enumerate(hist)) == total for hist in [four, eight])
        assert four[3] == 0
        n = fundamental_count(x)
        floor_sum = sum((s//3)*count for s, count in enumerate(four))
        tails = Counter()
        for s, count in enumerate(eight):
            if count:
                digits = decoded_tails(s, 3)
                assert list(digits) == sorted(digits, reverse=True)
                for level, d in enumerate(digits, 1):
                    tails[level] += d*count
        tails[0] = n
        ranks = {j:tails[j]-tails[j+1] for j in range(max(tails)+1)}
        assert all(v >= 0 for v in ranks.values())
        assert ranks[0] == n-total+3*floor_sum and sum(ranks.values()) == n
        assert sum(repunit(3, j)*v for j, v in ranks.items()) == total
        if x <= max(-d for d in fields):
            assert Counter(len(a) for d, a in fields.items() if -d <= x) == ranks
            assert sum(m for d, m in cubic.items() if -d <= x) == total
        # The earlier, per-discriminant enumeration in README.md reports these
        # trivial-group and duplicate-cubic counts independently of short bins.
        earlier = {1_000_000:(182_323, 9_570), 4_000_000:(718_779, 44_910)}
        if x in earlier:
            assert (ranks[0], 3*floor_sum) == earlier[x]
        print(f"X={x:,}: {total:,} cubics, {n:,} quadratic fields, "
              f"rank counts {ranks}, sum of floors {floor_sum:,}")


def published_rank_comparison():
    # Mosunov and Jacobson, rank summaries below 2**40. See LargeRankCensus.md.
    ranks = (188_414_187_788, 139_513_153_577, 6_260_628_955, 23_481_723, 6_627)
    n = sum(ranks)
    cubic_total = sum(repunit(3, j)*v for j, v in enumerate(ranks))
    floor_sum = sum(repunit(3, j-1)*v for j, v in enumerate(ranks) if j)
    assert (n, cubic_total, floor_sum) == (334_211_458_670, 164_861_196_876, 6_354_641_998)
    assert ranks[0] == n-cubic_total+3*floor_sum
    print(f"Published rank tables below 2^40 imply sum of floors {floor_sum:,}, "
          f"normalized {floor_sum/n:.10f}")


if __name__ == "__main__":
    import argparse
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--census", type=Path, default=ROOT / "splitting-pattern-census.txt")
    parser.add_argument("--ray-counts", type=Path, default=ROOT / "QuotientResidueExamples.txt")
    parser.add_argument("--block-counts", type=Path, default=ROOT / "CubicBlockHistograms.txt")
    args = parser.parse_args()
    fields, cubic, ref = read_census(args.census)
    print("Finite group cases and minimum numbers of tests", group_checks())
    print("Rank multisets recovered and sharpness checked", rank_checks())
    for bound in sorted({min(10000, ref[0]), ref[0]}):
        finite_fields(fields, cubic, bound)
    for length, cap in [(5, 2), (6, 2), (9, 3)]:
        examples = window_witnesses(fields, length, cap)
        print(f"  length {length}, cap {cap}: starting point failing each possible alignment",
              [start for start, ds in examples])
    ray_check(fields, args.ray_counts)
    block_hist_check(args.block_counts, fields, cubic)
    published_rank_comparison()
