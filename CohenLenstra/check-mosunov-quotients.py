"""Recover quotient counts and bounded rank histories from Mosunov's 2014 thesis."""

import argparse
import hashlib
from collections import Counter, defaultdict
from fractions import Fraction
from math import isqrt, prod
from pathlib import Path

import pdfplumber
from pypdf import PdfReader

from rankfourier import energy, marked
from rankquotients import fundamental_count, quotient_moments, surjections


THESIS_SHA = "16b2c7285d913c680fcbfef168f2118d1da06a74c64488bb6f89cab99f0fa78a"
PRIMES = (3, 5, 7, 11, 13, 17, 19, 23)
BOUND = 2**40
SECTIONS = ((2, 26, range(117, 124)), (3, 28, (128, 129)), (4, 30, (132,)))


def fields_from_table(text, rank, table):
    start = text.index(f"Table 6.{table}")
    records = []
    for line in text[start:].splitlines():
        tokens = line.split()
        if len(tokens) <= 1 or not tokens[0].isdigit():
            continue
        if tokens == [str(j) for j in range(1, rank+1)]:
            continue  # Superscript-free extraction puts the column subscripts on their own line.
        assert len(tokens) == rank + 5, (table, line)
        p, *row = [int(t) if t != "*" else 0 for t in tokens]
        shape = tuple(row[:rank])
        even, even_count, odd, odd_count = row[rank:]
        assert p > 2 and all(p % k for k in range(2, isqrt(p)+1))
        assert min(shape) > 0 and shape == tuple(sorted(shape, reverse=True))
        assert (even == 0) == (even_count == 0) and (odd == 0) == (odd_count == 0)
        assert even % 4 == 0 and (odd == 0 or odd % 4 == 3)
        assert max(even, odd) < BOUND and even_count + odd_count > 0
        records.append((p, shape, even, even_count, odd, odd_count))
    assert records
    return records


def read_tables(path):
    assert hashlib.sha256(path.read_bytes()).hexdigest() == THESIS_SHA
    reader = PdfReader(path)
    hist = defaultdict(Counter)
    first = {}
    with pdfplumber.open(path) as independent:
        for rank, table, pages in SECTIONS:
            for i in pages:
                text = reader.pages[i-1].extract_text(extraction_mode="layout")
                primary = fields_from_table(text, rank, table)
                check = fields_from_table(independent.pages[i-1].extract_text(), rank, table)
                assert primary == check, (table, i)
                for p, shape, even, n, odd, m in primary:
                    assert shape not in hist[p]
                    hist[p][shape] = n+m
                    first[p, shape] = min(d for d in (even, odd) if d)

    def final_row(i):
        text = reader.pages[i-1].extract_text(extraction_mode="layout")
        rows = [s.split()[1:] for s in text.splitlines() if s.split()[:1] == ["240"]]
        assert len(rows) == 1
        with pdfplumber.open(path) as pdf:
            other = pdf.pages[i-1].extract_text().splitlines()
            assert any(s.split()[-len(rows[0]):] == rows[0] for s in other)
        return tuple(map(int, rows[0]))

    divisor = dict(zip(PRIMES, zip(*(final_row(i) for i in (108, 109, 110))), strict=True))
    ranks = ((3, 2), (5, 2), (7, 2), (11, 2), (3, 3), (5, 3), (7, 3), (3, 4))
    shape_counts = tuple(sum(n for shape, n in hist[p].items() if len(shape) == r)
                         for p, r in ranks)
    rank_counts = final_row(111)
    # Journal Table 9 also prints 6,260,628,955. The detailed rank-two
    # table contains ten fewer. Keep its unknown shape out of all results.
    assert (shape_counts[0], rank_counts[0]) == (6260628945, 6260628955)
    assert shape_counts[1:] == rank_counts[1:]
    print(f"3-rank two: detailed table {shape_counts[0]}, summary table {rank_counts[0]}.")
    assert first[3, (2, 2, 2)] == 364435991
    assert first[3, (1, 1, 1, 1)] == 653329427
    return hist, divisor, dict(zip(ranks, rank_counts))


def euler_bounds(p, terms=32):
    partial = prod(1-Fraction(1, p**i) for i in range(1, terms+1))
    return partial*(1-Fraction(1, (p-1)*p**terms)), partial


def rank_excess_history(path):
    """Read the p=3 columns of Tables 6.21 and 6.24 at every published cutoff."""
    assert hashlib.sha256(path.read_bytes()).hexdigest() == THESIS_SHA
    labels = {f"10{e}": 10**e for e in range(7, 13)}
    labels.update({f"{j}·1011": j*10**11 for j in range(2, 10)})
    labels["240"] = BOUND

    def extract(text):
        rows = {}
        for line in text.splitlines():
            parts = line.split()
            label = "".join(parts[:-8])
            if label in labels and all(t.isdigit() for t in parts[-8:]):
                bound = labels[label]
                assert bound not in rows
                rows[bound] = tuple(map(int, parts[-8:]))
        assert sorted(rows) == sorted(labels.values())
        return rows

    reader = PdfReader(path)
    with pdfplumber.open(path) as other:
        tables = []
        for page in (107, 110):
            rows = extract(reader.pages[page].extract_text(extraction_mode="layout"))
            assert rows == extract(other.pages[page].extract_text())
            tables.append(rows)
    divisibility, ranks = tables
    gamma_low, gamma_high = euler_bounds(3)
    total_previous, excess_previous = 0, 0
    print("cutoff fields rank2 rank3 rank4 excess marks deficit cumulative shell share-of-deficit")
    for cutoff in sorted(ranks):
        population = fundamental_count(cutoff-1)
        rank2, rank3, rank4 = (ranks[cutoff][i] for i in (0, 4, 7))
        nontrivial = divisibility[cutoff][0]
        trivial = population-nontrivial
        rank1 = nontrivial-rank2-rank3-rank4
        marks = 2*rank1 + 8*rank2 + 26*rank3 + 80*rank4
        excess = 6*rank2 + 24*rank3 + 78*rank4
        assert rank1 > 0 and 2*trivial == 2*population-marks+excess
        deficit = population-marks
        assert deficit > 0
        observed = Fraction(excess, population)
        window = Fraction(excess-excess_previous, population-total_previous)
        share_low, share_high = ((2*c-1-observed)*population/deficit
                                 for c in (gamma_low, gamma_high))
        assert 0 < share_low <= share_high < 1
        assert share_high-share_low < Fraction(1, 10**11)
        print(cutoff, population, rank2, rank3, rank4, excess, marks, deficit,
              f"{float(observed):.9f}", f"{float(window):.9f}", f"{float(share_low):.9f}")
        total_previous, excess_previous = population, excess
    assert (total_previous, excess_previous, marks) == (334211458670, 38127851988, 329722393752)


def total_variation_bounds(p, population, shapes, cyclic):
    """The only unresolved block consists of cyclic groups of order at least p^3."""
    eta_lo, eta_hi = euler_bounds(p)
    # The second coordinate is the model mass divided by eta.
    blocks = [(Fraction(n, population), Fraction(1, surjections(p, sh, sh)))
              for sh, n in shapes.items()]
    blocks.extend((Fraction(n, population), w) for n, w in zip(cyclic, (
        Fraction(1), Fraction(1, p-1), Fraction(1, p*(p-1)), Fraction(1, p*(p-1)**2))))
    accounted = sum(w for _, w in blocks)
    assert eta_hi*accounted < 1
    # Every omitted noncyclic type has empirical mass zero.
    lower = (1-eta_hi*accounted + sum(max(Fraction(), eta_lo*w-f, f-eta_hi*w) for f, w in blocks))/2
    upper = (1-eta_lo*accounted + sum(max(abs(f-eta_lo*w), abs(f-eta_hi*w)) for f, w in blocks))/2
    return lower, upper + min(blocks[-1][0], eta_hi*blocks[-1][1])


def report():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("thesis", type=Path)
    parser.add_argument("--rank-excess", action="store_true",
                        help="measure the missing rank excess at all 15 published cutoffs")
    args = parser.parse_args()
    if args.rank_excess:
        rank_excess_history(args.thesis)
        return
    hist, divisor, ranks = read_tables(args.thesis)
    population = fundamental_count(BOUND-1)
    print(f"{population} imaginary quadratic fields. {sum(map(len, hist.values()))} noncyclic types listed.")
    families = {}
    for p, shapes in sorted(hist.items()):
        if p == 3:
            complete = Counter({s:n for s,n in shapes.items() if len(s) >= 3})
            families[p] = quotient_moments(p, complete, 3)
            rank_totals = {j:ranks[3,j] for j in (2,3,4)}
            families[p][(1,1)] = sum(n*marked(p,2,j) for j,n in rank_totals.items())
            d1, d2, _ = divisor[p]
            cyclic_nontrivial = d1-sum(rank_totals.values())
            print(f"p=3 initial ranks 0 to 4: {[population-d1, cyclic_nontrivial, *rank_totals.values()]}")
            print(f"  after rank one, next ranks 0 and 1: {[d1-d2, cyclic_nontrivial-(d1-d2)]}")
            print(f"  total surjections onto C3: {2*cyclic_nontrivial+sum(n*(3**j-1) for j,n in rank_totals.items())}")
            for r in (3,4):
                next_ranks = [sum(n for sh,n in complete.items() if len(sh)==r and
                                  sum(e>=2 for e in sh)==s) for s in range(r+1)]
                print(f"  rank {r} to next: {next_ranks}, Fourier energy={float(energy(p,next_ranks)[1]):.9g}")
            continue
        families[p] = quotient_moments(p, shapes, 2)
        if p in PRIMES:
            d1, d2, d3 = divisor[p]
            tails = [d-sum(n for sh, n in shapes.items() if sum(sh) >= j)
                     for j, d in enumerate((d1,d2,d3), start=1)]
            cyclic = [population-d1, tails[0]-tails[1], tails[1]-tails[2], tails[2]]
            assert min(cyclic) >= 0 and sum(cyclic)+sum(shapes.values()) == population
            print(f"p={p} cyclic populations at exponents 0, 1, 2, >=3: {cyclic}")
            paths = Counter()
            for shape, n in shapes.items():
                paths[tuple(sum(e >= j for e in shape) for j in (1,2,3))] += n
            paths.update(dict(zip(((0,0,0),(1,0,0),(1,1,0),(1,1,1)), cyclic)))
            assert sum(paths.values()) == population
            print(f"  complete three-rank histories: {sorted(paths.items())}")
            if p in (3,5,7):
                first = [sum(n for h,n in paths.items() if h[:2] == (3,s)) for s in range(4)]
                print(f"  rank 3 to next: {first}, Fourier energy={float(energy(p,first)[1]):.9g}")
            lo, hi = total_variation_bounds(p, population, shapes, cyclic)
            print(f"  full distribution total variation bounds: {float(lo):.10f}, {float(hi):.10f}")
            for j, t in enumerate(tails, start=1):
                value = t*(p-1)*p**(j-1) + sum(n*surjections(p,sh,(j,)) for sh,n in shapes.items())
                print(f"  total surjections onto cyclic order {p**j}: {value}")
    print(f"{len(families)} odd primes, {sum(map(len, families.values()))} noncyclic targets with computed nonzero totals.")
    for p, target in ((3,(1,1)), (3,(1,1,1)), (3,(2,1,1)), (3,(2,2,2)), (3,(1,1,1,1)),
                      (5,(1,1,1)), (7,(1,1,1)), (19,(1,1,1)), (719,(1,1))):
        value = families[p].get(target, 0)
        print(f"p={p} target {target}: {value} maps, mean {value/population:.9f}")
    positive = [(value, p, sh) for p, shapes in families.items() for sh,value in shapes.items()]
    print(f"Largest computed noncyclic mean: {max(positive)}, over {population} fields.")


if __name__ == "__main__":
    report()
