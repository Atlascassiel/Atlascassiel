"""Invert the cubic rank and sextic coinvariant counts using exact arithmetic.

Run without arguments for the finite model checks. Pass the output of
check-cubic-descent.gp to reconstruct every observed quadratic frequency.
Each component of a shape is the exponent in the order of a cyclic factor.
"""

import ast
import re
import sys
from collections import Counter
from fractions import Fraction
from math import prod
from pathlib import Path
from runpy import run_path


partitions = run_path(Path(__file__).with_name("check-bounded-readings.py"))["partitions"]


def change_length(shape, old, new):
    parts = list(shape)
    if old:
        parts.remove(old)
    if new:
        parts.append(new)
    return tuple(sorted(parts, reverse=True))


def kernel_edges(p, shape):
    """For each possible kernel, count the index-p subgroups of that type."""
    edges = {}
    for length in set(shape):
        above = sum(a > length for a in shape)
        at_least = above + shape.count(length)
        edges[change_length(shape, length, length - 1)] = (
            p**at_least - p**above
        ) // (p - 1)
    return edges


def automorphisms(p, shape):
    """Count the successive independent components of a surjective endomorphism."""
    def killed(level):
        return p**sum(min(level, a) for a in shape)

    return prod(killed(a) - p**i*killed(a - 1) for i, a in enumerate(shape))


def parents(kernel, rank):
    if len(kernel) + 1 == rank:
        return (change_length(kernel, 0, 1),)
    if len(kernel) == rank:
        return tuple(change_length(kernel, a, a + 1) for a in set(kernel))
    return ()


def recover(p, size, tagged):
    """At fixed order, solve for parent counts by increasing smallest exponent."""
    counts = {}
    for shape in sorted(partitions(size), key=min):
        rank, shortest = len(shape), min(shape)
        kernel = change_length(shape, shortest, shortest - 1)
        count = Fraction(tagged.get((kernel, rank - 1), 0))
        for other in parents(kernel, rank):
            if other != shape:
                assert min(other) < shortest
                count -= kernel_edges(p, other)[kernel]*counts[other]
        counts[shape] = count/kernel_edges(p, shape)[kernel]
    return counts


def check_model(p, limit):
    tested = 0
    for size in range(1, limit + 1):
        joint, synthetic, truth = Counter(), Counter(), {}
        for i, shape in enumerate(partitions(size)):
            edges = kernel_edges(p, shape)
            assert (p - 1)*sum(edges.values()) == p**len(shape) - 1
            truth[shape] = 1 + (37*i + size) % 23
            for kernel, multiplicity in edges.items():
                tag = (kernel, len(shape) - 1)
                joint[tag] += Fraction((p - 1)*multiplicity, automorphisms(p, shape))
                synthetic[tag] += multiplicity*truth[shape]
                tested += 1
        assert recover(p, size, synthetic) == truth
        for kernel in partitions(size - 1):
            rank = len(kernel)
            mass = Fraction(1, automorphisms(p, kernel))
            assert joint[kernel, rank] == mass/p**rank
            assert joint[kernel, rank - 1] == mass*(1 - Fraction(1, p**rank))
    print(f"p={p}: checked {tested} edges, both rank probabilities and every inverse through order p^{limit}")


def group_shape(orders):
    exponents = []
    for order in orders:
        exponent = 0
        while order > 1 and order % 3 == 0:
            order //= 3
            exponent += 1
        assert order == 1 and exponent > 0
        exponents.append(exponent)
    return tuple(sorted(exponents, reverse=True))


def check_census(path):
    source = path.read_text()
    assert "all cubic descent checks passed" in source
    fields = int(re.search(r"quadratic fields=(\d+)", source)[1])
    joint, observed = {}, {}
    for label, group, count in re.findall(r"^(QDATA|FDATA) (.+) (\d+)$", source, re.M):
        entry = ast.literal_eval(group)
        if label == "QDATA":
            observed[group_shape(entry)] = int(count)
        else:
            orders, rank = entry
            joint[group_shape(orders), rank] = int(count)
    assert observed and joint
    actual = {}
    for size in range(1, max(sum(kernel) + 1 for kernel, _ in joint) + 1):
        actual.update(recover(3, size, joint))
    actual[()] = fields - sum(actual.values())
    assert {group: count for group, count in actual.items() if count} == observed
    print(f"All {fields} quadratic 3-class groups recovered in aggregate using only cubic rank, "
          f"sextic coinvariant type and the number of discriminants. Counts by exponent partition: {observed}")


if __name__ == "__main__":
    for prime in (3, 5, 7, 11):
        check_model(prime, 16)
    if len(sys.argv) == 2:
        check_census(Path(sys.argv[1]))
