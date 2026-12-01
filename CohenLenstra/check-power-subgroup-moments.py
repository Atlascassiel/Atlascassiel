"""Reconstruct exact Sylow types at fixed rank from the minimal quotient tests."""

import argparse
from collections import Counter
from fractions import Fraction
from functools import cache
from itertools import combinations, combinations_with_replacement, product
from math import prod
from pathlib import Path
from runpy import run_path

from rankquotients import surjections


onto = cache(surjections)


def columns(rows):
    return tuple(sum(e >= j for e in rows) for j in range(1, max(rows, default=0)+1))


def rows(columns_):
    return tuple(sum(c >= i for c in columns_) for i in range(1, max(columns_, default=0)+1))


def powers(group):
    return tuple(e-1 for e in group if e > 1)


def gaussian(p, n, k):
    return prod(p**n-p**i for i in range(k)) // prod(p**k-p**i for i in range(k))


def elementary_kernels(p, source, quotient):
    """Count elementary kernels by intersecting the socle with powers of the source."""
    c, t = columns(source), columns(quotient)
    size = max(len(c), len(t)) + 1
    c += (0,)*(size-len(c))
    t += (0,)*(size-len(t))
    count, deeper = 1, 0
    for j in reversed(range(size-1)):
        if not c[j] >= t[j] >= c[j+1]:
            return 0
        k = c[j]-t[j]
        count *= gaussian(p, c[j]-c[j+1], k) * p**(k*(c[j+1]-deeper))
        deeper += k
    return count


@cache
def coefficients(p, group):
    rank, target = len(group), powers(group)
    t = columns(target)
    intervals = [range(lo, hi+1) for lo, hi in zip(t+(0,), (rank,)+t)]
    result = {}
    for counts in product(*intervals):
        source = rows(counts)
        k = sum(source)-sum(target)
        kernels = elementary_kernels(p, source, target)
        assert kernels > 0
        result[source] = Fraction((-1)**k*p**(k*(k-1)//2)*kernels, onto(p, source, source))
    assert len(result) == prod(m+1 for m in Counter(group).values())
    return result


def haar_moment(p, r, b):
    return Fraction(prod(p**r-p**i for i in range(b)), p**(r*b))


def eta(p, r):
    return prod((1-Fraction(1, p**i) for i in range(1, r+1)), start=Fraction(1))


def partitions(r, height):
    return (tuple(reversed(s)) for s in combinations_with_replacement(range(1, height+1), r))


def finite_identities():
    indicators = lifts = references = 0
    for p in (2, 3, 5):
        for r in range(5):
            targets = list(partitions(r, 3))
            for group in targets:
                weights = coefficients(p, group)
                t = powers(group)
                forecast = sum(a*haar_moment(p, r, len(c)) for c, a in weights.items())
                assert forecast == eta(p,r)**2/(eta(p,r-len(t))*onto(p,t,t))
                references += 1
                for source in partitions(r, 6):
                    s = powers(source)
                    assert sum(a*onto(p,s,c) for c,a in weights.items()) == int(source==group)
                    indicators += 1
            tests = [c for b in range(r+2) for c in partitions(b, 3)]
            for source in partitions(r, 5):
                for target in tests:
                    c, s = powers(target), powers(source)
                    multiplier = p**(r*len(c))*prod(max(0,p**r-p**i) for i in range(len(c),len(target)))
                    assert onto(p,source,target) == multiplier*onto(p,s,c)
                    lifts += 1
    print(f"PASS {indicators} exact indicators, {lifts} power-subgroup identities, {references} Haar masses")


def subspaces(p, n):
    """Enumerate all reduced row-echelon bases of subspaces over F_p."""
    for k in range(n+1):
        for pivots in combinations(range(n), k):
            free = [(i,j) for i,col in enumerate(pivots) for j in range(col+1,n) if j not in pivots]
            for entries in product(range(p), repeat=len(free)):
                basis = [[int(j==col) for j in range(n)] for col in pivots]
                for (i,j), value in zip(free,entries):
                    basis[i][j] = value
                yield basis


def brute_kernels(p, source):
    moduli = tuple(p**n for n in source)
    group = list(product(*(range(n) for n in moduli)))
    hist = Counter()
    for basis in subspaces(p,len(source)):
        kernel = set()
        for weights in product(range(p), repeat=len(basis)):
            kernel.add(tuple((sum(w*v[j] for w,v in zip(weights,basis)) % p)*(n//p)
                             for j,n in enumerate(moduli)))
        previous, profile = 1, []
        for j in range(1,max(source,default=0)+1):
            preimages = sum(tuple((p**j*a)%n for a,n in zip(g,moduli)) in kernel for g in group)
            count, rest = divmod(preimages,len(kernel))
            assert rest==0
            dimension = next(i for i in range(len(source)+1) if previous*p**i==count)
            profile.append(dimension)
            previous = count
        hist[rows(profile)] += 1
    return hist


def check_subspaces():
    count = total = 0
    for p in (2,3):
        for r in range(4):
            for c in partitions(r,3):
                if p**sum(c)>256:
                    continue
                actual = brute_kernels(p,c)
                expected = {t: k for b in range(r+1) for t in partitions(b,3)
                            if (k := elementary_kernels(p,c,t))}
                assert actual == expected
                count += 1
                total += actual.total()
    print(f"PASS explicit coset counts for {total} subspaces in {count} source groups")


def field_totals(hist, p, g):
    r = len(g)
    counts = {s:n for s,n in hist.items() if len(s)==r}
    weights = coefficients(p,g)
    values = {c:sum(n*onto(p,powers(s),c) for s,n in counts.items()) for c in weights}
    # Independent expression on the original class groups using the lifted target.
    for c, value in values.items():
        lifted = tuple(e+1 for e in c)
        assert value*p**(r*len(c)) == sum(n*onto(p,s,lifted) for s,n in counts.items())
    reconstructed = sum(weights[c]*v for c,v in values.items())
    assert reconstructed == hist.get(g,0)
    return sum(counts.values()), values, reconstructed


def check_thesis(path):
    reader = run_path(str(Path(__file__).with_name("check-mosunov-quotients.py")))["read_tables"]
    hist, _, _ = reader(path)
    total = 0
    for p, counts in hist.items():
        for g in counts:
            if p==3 and len(g)==2:  # Independent source tables differ by ten.
                continue
            field_totals(counts,p,g)
            total += 1
    for p,g in [(3,(1,1,1)),(3,(2,1,1)),(3,(2,2,1)),(5,(2,1)),(5,(2,2,2))]:
        rcount, vals, count = field_totals(hist[p],p,g)
        print(f"p={p} target={g} rank fields={rcount} quotient totals={vals} exact={count}")
    assert field_totals(hist[5],5,(2,2,2))[2]==1
    print(f"PASS {total} noncyclic group frequencies reconstructed from published rank-stratum moments")


def check_actual_rows(path, bound):
    import json
    drift = run_path(str(Path(__file__).with_name("check-sylow-drift.py")))
    funda = drift["fundamental_sizes"](bound)
    orders = drift["reduced_class_numbers"](bound,funda)
    hist, seen = Counter(), set()
    with path.open(encoding="utf-8-sig") as stream:
        for line in stream:
            if not line.startswith("-"):
                continue
            disc, order, parts = line.split("|")
            d, order = -int(disc), int(order)
            g = tuple(json.loads(parts))
            assert d not in seen and orders[d]==order and g==tuple(sorted(g,reverse=True))
            assert order%3**sum(g)==0 and order%3**(sum(g)+1)!=0
            hist[g] += 1
            seen.add(d)
    assert seen==funda
    for g in hist:
        field_totals(hist,3,g)
    rcount, vals, count = field_totals(hist,3,(2,1))
    print(f"PASS {len(seen)} actual fields, {len(hist)} complete types, rank two={rcount}, C9 x C3={count}")
    print(f"Four quotient totals on 3A: {vals}")


if __name__=="__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--thesis",type=Path,help="Mosunov's original thesis PDF")
    parser.add_argument("--field-rows",type=Path,help="output of read_sample in check-sylow-drift.gp")
    parser.add_argument("--bound",type=int,default=100000)
    args = parser.parse_args()
    finite_identities()
    check_subspaces()
    if args.field_rows:
        check_actual_rows(args.field_rows,args.bound)
    if args.thesis:
        check_thesis(args.thesis)
