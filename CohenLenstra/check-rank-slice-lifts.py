"""Check how one lifted cyclic factor changes the measured quotient counts."""

from itertools import combinations_with_replacement
from math import prod
from pathlib import Path
from runpy import run_path


source = Path(__file__).parent
quotient_count = run_path(str(source / "check-rank-moment-envelope.py"))["quotient_count"]


def test_factors():
    total = 0
    for p in (3, 5, 7):
        for r in range(6):
            for group in combinations_with_replacement(range(1, 5), r):
                for core in ((), (2,), (3,), (2, 2), (2, 3)):
                    b = len(core)
                    for k in range(4):
                        multiplier = prod(max(0, p**r-p**i) for i in range(b, b+k))
                        lifted = quotient_count(p, group, core+(1,)*k)
                        reference = quotient_count(p, group, (1,)*(b+k))
                        assert lifted-reference == multiplier*(
                            quotient_count(p, group, core)-quotient_count(p, group, (1,)*b))
                        total += 1
    print(f"PASS {total} finite quotient comparisons after adjoining elementary factors")


def census():
    # Mosunov's cyclic and noncyclic tables, reconciled in LargeRankCensus.md.
    # Each row gives the number with next rank 0,1,... at the specified first rank.
    rows = {1: (93015537573, 46497616004), 3: (13409768, 9669177, 401630, 1148),
            4: (3799, 2702, 126, 0, 0)}
    three_generator_totals = [0, 0]
    for r, counts in rows.items():
        t = 3**r
        images = sum(n*t*(3**s-1) for s, n in enumerate(counts))
        elementary = sum(counts)*(t-1)
        print(f"r={r} fields={sum(counts)} C9={images} C3={elementary} excess={images-elementary}")
        if r >= 3:
            multiplier = (t-3)*(t-9)
            three_generator_totals[0] += multiplier*images
            three_generator_totals[1] += multiplier*elementary
    assert three_generator_totals == [266304399840, 266724091296]
    print("PASS published three-generator totals, exact signed excess", three_generator_totals[0]-three_generator_totals[1])


if __name__ == "__main__":
    test_factors()
    census()
