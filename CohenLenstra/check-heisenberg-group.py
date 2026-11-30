"""Verify the degree-nine actions of the group Heisenberg(3) semidirect C2."""

from collections import Counter
from functools import cache
from itertools import product


identity = (0, 0, 0, 0)
group = frozenset(product(range(3), range(3), range(3), range(2)))


@cache
def multiply(g, h):
    a, b, z, sign = g
    c, d, t, flip = h
    if sign:
        c, d = -c, -d
    # Half of a determinant equals twice that determinant in F_3.
    return ((a + c) % 3, (b + d) % 3, (z + t + 2*(a*d - b*c)) % 3, sign ^ flip)


@cache
def inverse(g):
    return next(h for h in group if multiply(g, h) == identity)


def generate(generators):
    found, pending = {identity}, [identity]
    while pending:
        a = pending.pop()
        for b in generators:
            value = multiply(a, b)
            if value not in found:
                found.add(value)
                pending.append(value)
    return frozenset(found)


def conjugate(subgroup, g):
    return frozenset(multiply(multiply(g, h), inverse(g)) for h in subgroup)


def cosets(subgroup):
    return {frozenset(multiply(g, h) for h in subgroup) for g in group}


def cycles(g, domain):
    remaining = domain.copy()
    lengths = []
    while remaining:
        starting = next(iter(remaining))
        current, length = starting, 0
        while current in remaining:
            remaining.remove(current)
            current = frozenset(multiply(g, h) for h in current)
            length += 1
        assert current == starting
        lengths.append(length)
    return tuple(sorted(lengths))


def main():
    assert all(multiply(multiply(a, b), c) == multiply(a, multiply(b, c))
               for a, b, c in product(group, repeat=3))
    cyclic = {g: generate([g]) for g in group}
    threes = {sub for sub in cyclic.values() if len(sub) == 3}
    involutions = {g for g in group if len(cyclic[g]) == 2}
    assert len(involutions) == 9
    center = {a for a in group if all(multiply(a, b) == multiply(b, a) for b in group)}
    assert center == {(0, 0, z, 0) for z in range(3)}
    # Every order-six subgroup has an involution and a normal subgroup of order three.
    sixes = {generate([t, *sub]) for t in involutions for sub in threes if conjugate(sub, t) == sub}
    assert all(len(sub) == 6 for sub in sixes)
    faithful = set()
    for sub in sixes:
        orbit = frozenset(conjugate(sub, g) for g in group)
        if frozenset.intersection(*orbit) == {identity}:
            faithful.add(orbit)
    assert len(faithful) == 4
    for orbit in faithful:
        sub = next(iter(orbit))
        parents = {generate([*sub, g]) for g in group - sub}
        cubic = [s for s in parents if len(s) == 18]
        assert len(cubic) == 1 and all(conjugate(sub, g) == sub for g in cubic[0])
        assert len(cubic[0]) // len(sub) == 3
        domain = cosets(sub)
        assert len(domain) == 9
        types = Counter(cycles(g, domain) for g in group)
        assert {cycles(t, domain) for t in involutions} == {(1, 1, 1, 2, 2, 2)}
        assert min(9 - len(shape) for shape in types if len(shape) < 9) == 3
    print("All 54 elements passed associativity. Four conjugacy classes of faithful "
          "index-nine stabilizers each have one cubic subfield and a cyclic degree-three "
          "extension above it. Every involution has three fixed points and three transpositions.")


if __name__ == "__main__":
    main()
