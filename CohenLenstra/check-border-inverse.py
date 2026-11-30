"""Recover field group counts from the pooled distribution after a random border."""

import argparse
from collections import Counter
from fractions import Fraction as F
from functools import cache
from itertools import product
from math import prod
from pathlib import Path
from runpy import run_path

from rankquotients import surjections


def log_order(p, n):
    value = 0
    while n > 1:
        assert n % p == 0
        n //= p
        value += 1
    return value


@cache
def subgroup_quotients(p, target):
    """Enumerate actual subgroups, their ranks and their quotient types."""
    moduli = [p**a for a in target]
    elements = list(product(*(range(m) for m in moduli)))
    index = {x:i for i,x in enumerate(elements)}
    size = len(elements)
    add = [[index[tuple((u+v)%m for u,v,m in zip(x,y,moduli))] for y in elements]
           for x in elements]
    times_p = [index[tuple(p*u % m for u,m in zip(x,moduli))] for x in elements]
    trivial = frozenset([0])
    pending, known = [trivial], {trivial}
    types = Counter()
    while pending:
        subgroup = pending.pop()
        rank = log_order(p,sum(times_p[u]==0 for u in subgroup))
        images = list(range(size))
        previous, columns = 0, []
        for _ in range(max(target,default=0)):
            images = [times_p[u] for u in images]
            count = sum(u in subgroup for u in images)//len(subgroup)
            current = log_order(p,count)
            columns.append(current-previous)
            previous = current
        quotient = tuple(sum(c>=i for c in columns) for i in range(1,1+max(columns,default=0)))
        assert p**sum(quotient)*len(subgroup) == size
        types[rank,quotient] += 1
        accounted = set(subgroup)
        for g in range(1,size):
            if g in accounted:
                continue
            cosets = set(subgroup)
            h = g
            while h not in subgroup:
                cosets.update(add[h][u] for u in subgroup)
                h = add[h][g]
            # Adding another member of g+subgroup gives the same subgroup.
            accounted.update(add[g][u] for u in subgroup)
            child = frozenset(cosets)
            if child not in known:
                known.add(child)
                pending.append(child)
    assert types.total() == len(known)
    return types


def inverse(p, target, observed):
    result = F(0)
    for (rank,quotient), count in subgroup_quotients(p,target).items():
        coefficient = prod(1-p**i for i in range(1,rank+1))
        result += count * coefficient * p**sum(quotient) * observed(quotient)
    return result


def border_law(source,p,k,quotient_type):
    r, modulus = len(source),p**k
    result = Counter()
    for row in product(range(modulus),repeat=2*r+1):
        matrix = [[p**e if i==j else 0 for j in range(r)]+[row[i]]
                  for i,e in enumerate(source)] + [list(row[r:])]
        result[quotient_type(matrix,p,k)] += 1
    return result


def verify(p,groups,quotient_type):
    k = 2
    raw = Counter(tuple(min(e,k) for e in shape) for size,shape in groups.items() if size > 4)
    original = {shape:F(n,raw.total()) for shape,n in raw.items()}
    bordered, borders = Counter(),0
    for shape,frequency in original.items():
        law = border_law(shape,p,k,quotient_type)
        borders += law.total()
        for output,n in law.items():
            bordered[output] += frequency*F(n,law.total())
    assert sum(bordered.values()) == 1

    @cache
    def after(target):
        return sum(q*surjections(p,g,target) for g,q in bordered.items())

    # The zero surjection moment certifies the input rank bound from the bordered law.
    assert inverse(p,(1,1,1),after) == 0
    targets = [(),(1,),(1,1),(2,),(2,1),(2,2)]
    moments = {shape:inverse(p,shape,after) for shape in targets}
    recovered = {}
    for target in sorted(targets,key=lambda g:(sum(g),g),reverse=True):
        remainder = moments[target]-sum(q*surjections(p,g,target) for g,q in recovered.items())
        recovered[target] = remainder/surjections(p,target,target)
    assert {g:q for g,q in recovered.items() if q} == original
    assert all(q*raw.total()==raw[g] for g,q in recovered.items())
    for target in targets+[(1,1,1)]:
        assert inverse(p,target,lambda _: F(1)) == 1
        assert inverse(p,target,after) == sum(q*surjections(p,g,target) for g,q in original.items())
    print(f"{raw.total()} fields with discriminant below -4, {borders} distinct matrix borders")
    print("input rank >= 3 ruled out by the inverse of the pooled (C3)^3 surjection moment")
    print("reconstructed class group counts modulo 9",
          {g:int(q*raw.total()) for g,q in sorted(recovered.items())})
    deficit = 1-moments[(1,)]
    cyclic_contrast = 9*after((2,))-moments[(2,)]
    plane_contrast = 9*after((1,1))-moments[(1,1)]
    assert cyclic_contrast == 8-2*deficit and plane_contrast == 8-8*deficit
    print(f"degree-nine contrasts: cyclic {cyclic_contrast}, plane {plane_contrast}, "
          f"difference {cyclic_contrast-plane_contrast} = 6 * {deficit}")
    for g in [(1,),(1,1),(2,),(2,1),(2,2)]:
        print(f"  target {g}, after={after(g)}, recovered before={moments[g]}")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--gp", default="gp")
    parser.add_argument("--bound", type=int, default=120000)
    args = parser.parse_args()
    if not 7 <= args.bound <= 120000:
        parser.error("the certified rank-two census covers cutoffs from 7 through 120000")
    work = Path(__file__).parent
    data = run_path(str(work/"check-sylow-drift.py"))["field_groups"](args.gp,args.bound)
    check = run_path(str(work/"check-prime-change-law.py"))["quotient_type"]
    verify(3,data,check)
