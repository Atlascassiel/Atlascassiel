"""Check exact order-three survival after uniform classes and actual split primes."""

import argparse
from ast import literal_eval
from collections import Counter
from fractions import Fraction as F
from functools import cache
from itertools import combinations, product
from math import prod
from pathlib import Path
from runpy import run_path


def generating_probability(p, rank, t):
    if rank > t:
        return F(0)
    return prod((1 - F(p**i, p**t) for i in range(rank)), start=F(1))


def uniform_probabilities(p, a, t):
    r = len(a)
    total = (p**r - 1) // (p - 1)
    long = (p**sum(e >= 2 for e in a) - 1) // (p - 1)
    zero = generating_probability(p, r, t)
    order_p = long * zero
    if r:
        order_p += (total-long) * generating_probability(p, r-1, t)
    return zero, order_p / p**t


def check_uniform(field_rows):
    module = run_path(str(Path(__file__).with_name("check-uniform-class-quotients.py")))
    tested = 0
    for p in (3, 5):
        for k in range(6):
            for a in module["partitions"](k, k):
                for t in range(7):
                    law = module["transition"](p, a, t)
                    zero, small = uniform_probabilities(p, a, t)
                    assert (zero, small) == (law.get((), 0), law.get((1,), 0))
                    first = F(p**len(a) - 1, (p-1)*p**t)
                    margin = F(p**(2*len(a)), p**(2*t)) * (
                        F(1, p*(p-1)) + F(1, p*(p-1)**2))
                    assert 0 <= 1-zero-small <= first-small <= margin
                    tested += 1
    print("Uniform distributions verified against the full transition:", tested)
    if field_rows:
        rows = module["shared"]["group_checks"]["field_slices"](field_rows)
        hist = {a:n for orders in rows.values() for a,n in orders.items()}
        n = sum(hist.values())
        t = 6
        zero = sum(k*uniform_probabilities(3,a,t)[0] for a,k in hist.items()) / n
        small = sum(k*uniform_probabilities(3,a,t)[1] for a,k in hist.items()) / n
        first = F(sum(k*(3**len(a)-1) for a,k in hist.items()), 2*n*3**t)
        assert n == 30392 and small <= first
        print("Uniform classes in 30392 fields, t=6:", "C3", small,
              "larger", 1-zero-small, "hyperplane estimate", first)


@cache
def finite_group(moduli):
    # PARI encodes the first cyclic coordinate as the least significant digit.
    elements = tuple(tuple(reversed(e)) for e in product(*(range(m) for m in moduli[::-1])))
    indices = {e:i for i,e in enumerate(elements)}
    addition = [[indices[tuple((x+y)%m for x,y,m in zip(a,b,moduli))]
                 for b in elements] for a in elements]

    @cache
    def join(subgroup, v):
        if v in subgroup:
            return subgroup
        enlarged = set(subgroup)
        w = v
        while w not in subgroup:
            enlarged.update(addition[x][w] for x in subgroup)
            w = addition[w][v]
        return frozenset(enlarged)

    initial = frozenset([0])
    subgroups = {initial}
    pending = [initial]
    while pending:
        s = pending.pop()
        for v in range(len(elements)):
            h = join(s, v)
            if h not in subgroups:
                subgroups.add(h)
                pending.append(h)
    hyperplanes = [h for h in subgroups if 3*len(h) == len(elements)]
    next_level = [(j, sum(j <= h for h in hyperplanes))
                  for j in subgroups if 9*len(j) == len(elements)]
    assert all(weight in (1,4) for _,weight in next_level)
    return len(elements), join, hyperplanes, next_level


def actual_probabilities(moduli, labels, t):
    size, join, hyperplanes, next_level = finite_group(moduli)
    counts = Counter(labels or [0])
    assert all(0 <= x < size for x in counts)
    histories = Counter({frozenset([0]): 1})
    for _ in range(t):
        expanded = Counter()
        for s,n in histories.items():
            for v,k in counts.items():
                expanded[join(s,v)] += n*k
        histories = expanded
    denominator = sum(counts.values())**t
    assert sum(histories.values()) == denominator
    zero = sum(n for s,n in histories.items() if len(s) == size)
    small = sum(n for s,n in histories.items() if 3*len(s) == size)
    def contained(h):
        return sum(n for v,n in counts.items() if v in h)**t
    first = sum(contained(h) for h in hyperplanes)
    upper = sum(weight * contained(j) for j,weight in next_level)
    direct = sum(n * sum(s <= h for h in hyperplanes) for s,n in histories.items())
    assert direct == first
    assert 0 <= denominator-zero-small <= first-small <= upper
    return tuple(F(a,denominator) for a in (zero, small, first, upper))


def check_prime_rows(path):
    rows, footer = {}, None
    for line in path.read_text(encoding="utf-8-sig").splitlines():
        if line.startswith("FIELD|"):
            _,d,moduli,labels = line.split("|")
            assert int(d) not in rows
            rows[int(d)] = tuple(literal_eval(moduli)), literal_eval(labels)
        if line.startswith("COMPLETE|"):
            footer = tuple(map(int,line.split("|")[1:]))
    assert footer and footer[:3] == (10000,100,len(rows)) and len(rows) == 3043
    t = 5
    totals = [F(0)]*4
    for moduli,labels in rows.values():
        values = actual_probabilities(moduli,labels,t)
        totals = [a+b for a,b in zip(totals,values)]
    zero, small, first, upper = [a/len(rows) for a in totals]
    print("Split primes 100<q<=200, X=10000, t=5, fields",len(rows),
          "empty prime sets",sum(not labs for _,labs in rows.values()))
    print("C3",f"{float(small):.10f}","larger",f"{float(1-zero-small):.10f}",
          "hyperplane estimate",f"{float(first):.10f}","error bound",f"{float(upper):.10f}")
    print("PASS: actual split-prime histories and subgroup incidence agree in every field")
    primes = [q for q in range(101,201) if all(q%d for d in range(2,int(q**0.5)+1))]
    samples = {triple:[0,0,0] for triple in combinations(primes,3)}
    for d,(moduli,labels) in rows.items():
        size, join, planes, flags = finite_group(moduli)
        split = [q for q in primes if pow(d%q,(q-1)//2,q) == 1]
        classes = dict(zip(split, labels, strict=True))
        for triple in combinations(split,3):
            subgroup = frozenset([0])
            for q in triple:
                subgroup = join(subgroup, classes[q])
            order = size // len(subgroup)
            first = sum(subgroup <= k for k in planes)
            upper = sum(w for j,w in flags if subgroup <= j)
            assert int(order>=9) <= first-int(order==3) <= upper
            sample = samples[triple]
            sample[0] += 1
            sample[1] += order == 3
            sample[2] += order >= 9
    assert len(samples)==1330 and all(n for n,_,_ in samples.values())
    scaled = sorted(F(27*c,n) for n,c,_ in samples.values())
    middle = (scaled[664] + scaled[665])/2
    print("Common triples",len(samples),"split-field range",
          (min(v[0] for v in samples.values()),max(v[0] for v in samples.values())),
          "scaled C3 median", middle, "first triple counts", next(iter(samples.items())))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--field-rows", type=Path)
    parser.add_argument("--prime-rows", type=Path)
    args = parser.parse_args()
    check_uniform(args.field_rows)
    if args.prime_rows:
        check_prime_rows(args.prime_rows)
