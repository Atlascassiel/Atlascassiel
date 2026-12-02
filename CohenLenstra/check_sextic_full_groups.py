"""Verify the complete groups for the larger sextic window with PARI/GP and C++17."""

import argparse
import csv
import json
import subprocess
import sys
import tempfile
from bisect import bisect_left
from collections import Counter
from dataclasses import dataclass
from fractions import Fraction
from math import comb, isqrt, prod
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
from check_sextic_period_terms import marked_terms
from check_mirror_periods import definite_class_number

SCALE, CUTOFF = 16, 10_000
FIELDS = ["absD", "s", "v", "h", "complete_mod27", "marked_mod27",
          "upper", "invariants", "form_generators"]


@dataclass
class Case:
    A: int
    s: int
    v: int
    orders: list
    forms: list
    row: dict


def read_table(path, discovery):
    lines = path.read_text(encoding="utf-8").splitlines()
    if discovery:
        assert lines.pop() == "DONE 9172"
    rows = csv.DictReader(lines, delimiter="\t")
    if not discovery:
        assert rows.fieldnames == FIELDS
    cases = []
    for row in rows:
        orders = json.loads(row["invariants"])
        forms = json.loads(row["form_generators"])
        assert isinstance(orders, list) and 1 <= len(orders) == len(forms) < 40
        assert all(type(n) is int and n > 1 for n in orders)
        assert all(isinstance(q, list) and len(q) == 3 and
                   all(type(n) is int for n in q) for q in forms)
        cases.append(Case(int(row["absD"]), int(row["s"]), int(row["v"]), orders, forms, row))
    assert len(cases) == 9172 and all(x.A < y.A for x, y in zip(cases, cases[1:]))
    return cases


def verify_forms(cases):
    commands = ["default(factor_proven,1);", 'read("sextic_full_groups.gp");',
                "pop=full_parameters(10^24);", 'if(#pop!=9172,error("census size"));']
    for i, case in enumerate(cases, start=1):
        coordinates = [case.A, case.s, case.v]
        commands.append(f'if(pop[{i}]!={coordinates},error("parameter mismatch {i}"));')
        # The checked inputs below were parsed as integers. No table text is executed.
        commands.append(f"if(full_certificate({case.A},{case.orders},{case.forms})"
                        f'!={prod(case.orders)},error("group mismatch {i}"));')
        commands.append(f"print(full_marked_orders({case.A},{prod(case.orders)}));")
    commands.append('print("PASS all parameter pairs, relations and genus images")')
    run = subprocess.run(["gp", "-fq", "-s", "128M"], input="\n".join(commands)+"\n",
                         cwd=HERE, text=True, capture_output=True, check=True)
    output = run.stdout.splitlines()
    if (run.stderr.strip() or len(output) != len(cases)+1 or
            output[-1] != "PASS all parameter pairs, relations and genus images"):
        raise RuntimeError("PARI certificate failed: " + run.stderr[-800:])
    print(output[-1], flush=True)
    return [json.loads(line) for line in output[:-1]]


def run_bounds(binary, discriminants, scale, cutoff):
    data = "".join(f"{A}\n" for A in discriminants)
    run = subprocess.run([str(binary), str(scale), str(cutoff)], input=data,
                         text=True, capture_output=True, check=True)
    result = [(int(a), int(v)) for a, v in (line.split() for line in run.stdout.splitlines())]
    assert [a for a, _ in result] == list(discriminants)
    return [v for _, v in result]


def primes_through(limit):
    sieve = bytearray(b"\1")*(limit+1)
    sieve[:2] = b"\0\0"
    for p in range(2, isqrt(limit)+1):
        if sieve[p]:
            sieve[p*p::p] = bytes((limit-p*p)//p+1)
    return [p for p in range(2, limit+1) if sieve[p]]


def independent_bound(A, scale, cutoff):
    """Multiply the local power series by binomial coefficients, without log derivatives."""
    B = isqrt(A//3)
    L = (B**scale).bit_length()-1
    primes = primes_through(max(100_000, cutoff))
    ends = []
    split, ramified = [0]*(L+1), [0]*(L+1)
    last_count = 0
    for k in range(L+1):
        lo = 1 if k < scale else 2*ends[k-scale]
        boundary = lo + int((lo+1)**scale < 2**(k+1))
        assert boundary**scale < 2**(k+1) <= (boundary+1)**scale
        ends.append(boundary)
        if boundary <= max(100_000, cutoff):
            count = bisect_left(primes, boundary+1)
        else:
            count = (10000*scale*boundary)//(6931*k-11000*scale)
        count = max(last_count, count)
        split[k] = count-last_count
        last_count = count
    for p in primes:
        if p > min(cutoff, ends[-1]):
            break
        k = (p**scale).bit_length()-1
        if p == 2:
            symbol = 1 if -A%8 == 1 else -1
        else:
            symbol = pow(-A, (p-1)//2, p)
        if symbol != 1:
            split[k] -= 1
        if symbol == 0:
            ramified[k] += 1
    coeff = [1]+[0]*L
    for k, (s, r) in enumerate(zip(split, ramified)):
        if not (s or r):
            continue
        assert k and s >= 0 and r >= 0
        old = coeff.copy()
        for e in range(1, L//k+1):
            weight = sum(comb(s+r,j)*(comb(s+e-j-1,e-j) if s else int(e==j))
                         for j in range(min(s+r,e)+1))
            if weight:
                for n in range(e*k, L+1):
                    coeff[n] += weight*old[n-e*k]
    return sum(coeff)


def delay_interval():
    """Rational enclosure of W from u W'(u)=W(u-1), W=1 on [0,1]."""
    scale = 10**12
    step = 10_000
    lo, hi = [scale]*(step+1), [scale]*(step+1)
    for n in range(step, 4*step):
        lo.append(lo[-1]+lo[n-step]//(n+1))
        hi.append(hi[-1]+(hi[n+1-step]+n-1)//n)
    assert hi[38400] < 271754*10**7 and lo[38500] > 272298*10**7
    print("W(3.84), W(3.85) integer enclosures, denominator 10^12:",
          (lo[38400], hi[38400]), (lo[38500], hi[38500]))


def verify_prime_cutoffs(binary, cases, full_bounds):
    """Count exact Sylow types that can already be certified at each smaller cutoff."""
    primes = (3, 5, 7, 11)
    controls = {
        2: (0, 0, 0, 711),
        5: (0, 1, 448, 5775),
        13: (0, 58, 5174, 9172),
        50: (0, 3414, 9172, 9172),
        100: (0, 9046, 9172, 9172),
        500: (0, 9172, 9172, 9172),
        2000: (4103, 9172, 9172, 9172),
        CUTOFF: (9172, 9172, 9172, 9172),
    }
    discriminants = [case.A for case in cases]
    orders = [prod(case.orders) for case in cases]
    for cutoff, expected in controls.items():
        bounds = full_bounds if cutoff == CUTOFF else run_bounds(binary, discriminants, SCALE, cutoff)
        counts = tuple(sum(bound < p*order for bound, order in zip(bounds, orders, strict=True))
                       for p in primes)
        assert counts == expected, (cutoff, counts)
        print("Exact types at p=3,5,7,11 with splitting through", cutoff, counts)


def verify(cases, bounds, marked_orders, discovery):
    results, ratios = [], []
    complete, shapes, agreements = Counter(), Counter(), Counter()
    carried = [[0]*3 for _ in range(3)]
    marked_bins = [[0]*3 for _ in range(27)]
    order_witnesses = Counter()
    for case, upper, orders_at_primes in zip(cases, bounds, marked_orders, strict=True):
        h = prod(case.orders)
        assert h <= upper < 3*h, (case.A, h, upper)
        factors = []
        for n in case.orders:
            f = 1
            while n % 3 == 0:
                n //= 3
                f *= 3
            if f > 1:
                factors.append(f)
        assert len(factors) >= 2 and (8*h%27 in (9,18)) == (factors == [3,3])
        order_two, order_five = orders_at_primes
        assert (len(factors)==2 and order_two==order_five==3) == (factors==[3,3])
        order_witnesses[(order_two>3,order_five>3,len(factors)==2)] += 1
        H, centered, _ = marked_terms(case.s, case.v, case.A//3)
        S = 8*h
        R = S-H
        assert (R+H%9)%9 == 0 and S//9 == H//9+(R+H%9)//9
        full_residue = S%27
        complete[full_residue] += 1
        shapes[tuple(factors)] += 1
        carried[(H//9)%3][((R+H%9)//9)%3] += 1
        marked_bins[H%27][full_residue//9] += 1
        agreements["signed"] += (S-H)%27 == 0
        agreements["centered"] += (S-centered)%27 == 0
        ratios.append((Fraction(upper,h), case.A))
        values = [case.A, case.s, case.v, h, full_residue, H%27, upper,
                  json.dumps(case.orders,separators=(",",":")),
                  json.dumps(case.forms,separators=(",",":"))]
        if not discovery:
            assert [case.row[k] for k in FIELDS] == list(map(str,values))
        results.append(values)
    print("Complete signed residues:", dict(sorted(complete.items())))
    print("Signed and centered agreements:", dict(agreements))
    print("Carried digits, row floor(H/9) and column (R+(H mod 9))/9:", carried)
    print("Full residues 0,9,18 in each of the 27 marked bins:", marked_bins)
    print("3-primary invariant factors:", sorted(shapes.items(), key=lambda x:(-x[1],x[0])))
    print("Marked orders above three at 2 and 5, and rank equal to two:", dict(order_witnesses))
    for label, (ratio, A) in (("min",min(ratios)), ("max",max(ratios))):
        print(label, "upper/h =", ratio, "at D =", -A)
    print("Exact real part of the full Fourier average:",
          Fraction(2*complete[0]-complete[9]-complete[18], 2*len(cases)))
    return results


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--build-from", type=Path, help="raw output of full_discover(10^24)")
    parser.add_argument("--output", type=Path, help="fresh TSV path, only for --build-from")
    parser.add_argument("--prime-cutoffs", action="store_true",
                        help="also verify the odd-prime certificates at eight cutoffs")
    options = parser.parse_args()
    if bool(options.build_from) != bool(options.output):
        parser.error("use --build-from and --output together")
    cases = read_table(options.build_from or HERE/"SexticFullGroups.tsv", bool(options.build_from))
    marked_orders = verify_forms(cases)
    delay_interval()
    with tempfile.TemporaryDirectory() as directory:
        binary = Path(directory)/"rounded_bound"
        subprocess.run(["c++","-std=c++17","-O3",str(HERE/"rounded_ideal_bound.cpp"),
                        "-o",str(binary)], check=True)
        small = [23,31,163,4027,275511]
        checks = small+[cases[0].A,cases[-1].A]
        direct = [independent_bound(A,SCALE,CUTOFF) for A in checks]
        assert direct == run_bounds(binary,checks,SCALE,CUTOFF)
        assert all(definite_class_number(-A) <= v for A,v in zip(small,direct))
        bounds = run_bounds(binary,[c.A for c in cases],SCALE,CUTOFF)
        if options.prime_cutoffs:
            verify_prime_cutoffs(binary, cases, bounds)
    output = verify(cases,bounds,marked_orders,bool(options.build_from))
    if options.output:
        with options.output.open("x", encoding="utf-8", newline="") as stream:
            writer = csv.writer(stream,delimiter="\t",lineterminator="\n")
            writer.writerow(FIELDS)
            writer.writerows(output)
    print("PASS 9172 complete class groups and full residues")


if __name__ == "__main__":
    main()
