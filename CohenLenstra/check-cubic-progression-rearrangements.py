"""Construct synthetic marks matching the true total in every chosen arithmetic cell."""

from collections import defaultdict
from fractions import Fraction
from functools import lru_cache
from itertools import product
from math import prod
from pathlib import Path
from random import Random
from runpy import run_path
import sys


source = Path(__file__).parent
coefficient_counts = run_path(str(source / "check-cubic-collision-windows.py"))["coefficient_counts"]


@lru_cache(maxsize=None)
def surjections(domain, target):
    """Enumerate generator images in a product of cyclic groups."""
    elements = list(product(*(range(n) for n in target)))
    images = [[v for v in elements if all(order*x % n == 0 for x,n in zip(v,target))]
              for order in domain]
    count = 0
    for basis in product(*images):
        subgroup = {tuple(0 for _ in target)}
        for v, order in zip(basis,domain):
            subgroup = {tuple((a+j*x) % n for a,x,n in zip(u,v,target))
                        for u in subgroup for j in range(order)}
        count += len(subgroup) == len(elements)
    return count


def check_moments():
    constant = prod(1-Fraction(1,3**i) for i in range(1,8))
    assert Fraction(560,1000) < constant*(1-Fraction(1,2*3**7))
    assert constant < Fraction(561,1000)
    for b, expected_empty in [(4,Fraction(9,16)),(13,Fraction(27,52))]:
        heavy = Fraction(1,4*b*(b-1))
        nine = Fraction(1,6)
        simple = Fraction(1,2) - b*heavy - nine
        empty = 1-heavy-nine-simple
        assert min(empty,simple,nine,heavy) > 0 and empty == expected_empty
        assert 2*(simple+nine+b*heavy) == 4*b*(b-1)*heavy == 6*nine == 1
        rank = 2 if b==4 else 3
        law = {():empty, (3,):simple, (9,):nine, (3,)*rank:heavy}
        assert all(sum(v*surjections(g,h) for g,v in law.items()) == 1
                   for h in ((3,), (3,3), (9,)))
    for K in range(1,9):
        nodes = [3**r for r in range(K+2)]
        signed = [Fraction(1,prod(x-y for y in nodes if y != x)) for x in nodes]
        assert signed[0]
        for k in range(K+1):
            values = [prod(x-3**j for j in range(k)) for x in nodes]
            assert sum(d*y for d,y in zip(signed,values)) == 0
        assert sum(d*x**(K+1) for d,x in zip(signed,nodes)) == 1
    print("PASS three exact surjection means, two distinct trivial-group masses, eight interpolation orders")


def check(X, modulus, blocks, reference):
    fundamental, marks, _ = coefficient_counts(X, 2*X, ())
    cells = defaultdict(list)
    for d in range(X+1, 2*X+1):
        if fundamental[d]:
            block = (d-X-1)*blocks // X
            cells[block, d % modulus].append(d)
    if reference:
        true_row = "".join(chr(65+marks.get(d, 0)) if fundamental[d] else "."
                           for d in range(X+1, 2*X+1))
        assert reference[X] == true_row
    fields = sum(map(len, cells.values()))
    total = sum(marks.values())
    true_pairs = sum(m*(m-1) for m in marks.values())
    true_nonempty = sum(m>0 for m in marks.values())
    print(f"X={X} blocks={blocks} modulus={modulus} nonempty_cells={len(cells)} "
          f"fields={fields} marks={total} true_nonempty={true_nonempty} true_pairs={true_pairs}")
    for b in (1, 4, 13):
        sampler = Random(1009*X+b)
        alternative = {}
        heavy = single = max_prefix_gap = 0
        for field_sites in cells.values():
            A = sum(marks.get(d, 0) for d in field_sites)
            assert A <= len(field_sites)
            count, extra = divmod(A, b)
            occupied = sampler.sample(field_sites, count+extra)
            alternative.update((d, b) for d in occupied[:count])
            alternative.update((d, 1) for d in occupied[count:])
            heavy += count
            single += extra
            gap = 0
            for d in field_sites:
                gap += marks.get(d, 0) - alternative.get(d, 0)
                max_prefix_gap = max(max_prefix_gap, abs(gap))
            assert gap == 0
        assert all(fundamental[d] and m in {1,b} for d,m in alternative.items())
        assert sum(alternative.values()) == total == b*heavy+single
        pairs = sum(m*(m-1) for m in alternative.values())
        assert pairs == (b-1)*(total-single)
        assert len(alternative) == heavy+single
        for q in range(1, modulus+1):
            if modulus % q == 0:
                diff = [0]*q
                for d in range(X+1, 2*X+1):
                    diff[d % q] += marks.get(d, 0) - alternative.get(d, 0)
                assert not any(diff)
        print(f"  synthetic b={b} occupied={len(alternative)} singles={single} "
              f"pairs={pairs} max_cell_prefix_gap={max_prefix_gap}")
    for b in (4,13):
        heavy = singles = seen_marks = 0
        for sites in cells.values():
            A = sum(marks.get(d, 0) for d in sites)
            seen_marks += A
            due = seen_marks // (2*b*(b-1)) - heavy
            packed = min(A//b, due)
            left = A-b*packed
            assert packed+left <= len(sites)
            heavy += packed
            singles += left
        nine = fields//6
        assert nine <= singles
        empty = fields-heavy-singles
        to_c3 = 2*(singles+b*heavy)
        to_plane = 4*b*(b-1)*heavy
        assert to_c3 == 2*total
        assert 0 <= to_c3-to_plane < 4*b*(b-1)
        assert 0 <= fields-6*nine < 6
        print(f"  matched-moment construction b={b} trivial={empty} "
              f"surj_C3={to_c3} surj_C3xC3={to_plane} surj_C9={6*nine}")


if __name__ == "__main__":
    check_moments()
    reference = {}
    if len(sys.argv) > 1:
        for line in Path(sys.argv[1]).read_text(encoding="utf-8-sig").splitlines():
            before, row = line.split("|", 1)
            assert len(row) == int(before) and int(before) not in reference
            reference[int(before)] = row
        assert set(reference) == {1024, 4096, 16384, 65536}
    for args in [(1024,16,1),(4096,16,2),(16384,32,3),(65536,64,4)]:
        check(*args, reference)
    if reference:
        print("PASS genuine input agrees with independent Gauss composition at every integer")
    print("PASS cell and progression totals, legal mark sizes, occupied sites and ordered pairs")
