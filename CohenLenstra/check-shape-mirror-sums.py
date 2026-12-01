"""Check shape-dependent mirror precision and the first three Iwasawa digits."""
from ast import literal_eval
from collections import Counter
import csv
from fractions import Fraction
from itertools import combinations
from math import comb, isqrt
from pathlib import Path
import argparse
import subprocess
from tempfile import TemporaryDirectory

import shape_mirror_hecke as hecke


def rows(path):
    with path.open(encoding="utf-8", newline="") as stream:
        return {int(r["absD"]): r for r in csv.DictReader(stream, delimiter="\t")}


def three_order(value):
    if value == 0:
        return float("inf")
    count = 0
    while value % 3 == 0:
        count += 1
        value //= 3
    return count


def mod_three(value):
    numerator, denominator = value.as_integer_ratio()
    if denominator % 3 == 0:
        raise ArithmeticError("divided difference has a 3-adic denominator")
    return numerator * pow(denominator, -1, 3) % 3


def measure(s, a, b):
    points = [Fraction(0), Fraction(-3, 4), Fraction(-63, 64)]
    values = [Fraction(s), Fraction(2 * a, 5), Fraction(-26 * b)]
    digits = []
    for depth in range(3):
        digits.append(mod_three(values[0]))
        values = [(values[i + 1] - values[i]) / (points[i + depth + 1] - points[i])
                  for i in range(len(values) - 1)]
    return digits


def verify():
    directory = Path(__file__).resolve().parent
    norms = rows(directory / "SexticNormCensus.tsv")
    groups = rows(directory / "SexticCubicMarks.tsv")
    sums = rows(directory / "ShapeMirrorSums.tsv")
    if len(norms) != 46 or norms.keys() != groups.keys() or norms.keys() != sums.keys():
        raise ValueError("the three discriminant lists differ")
    guarantee, attained, lambdas, detected = Counter(), Counter(), Counter(), Counter()
    examples, full_rules, characters, profiled = [], Counter(), Counter(), 0
    for absolute in norms:
        s = int(norms[absolute]["S"])
        row = sums[absolute]
        def read(exponent, scale_squared):
            value = row.get(f"M{exponent}_at_{scale_squared}d_mod_4782969")
            return int(value) if value else None
        a, b = read(1, 1), read(3, 1)
        factors = tuple(literal_eval(groups[absolute]["3_primary_factors"]))
        e = [three_order(order) for order in factors]
        if any(3 ** v != order for v, order in zip(e, factors)) or e != sorted(e, reverse=True):
            raise ValueError("unexpected 3-primary invariant factors")
        k = 2 + sum(min(v, 2) for v in e[1:])
        exact = min(14, three_order(b - s))
        digits = measure(s, a, b)
        lam = next((j for j, x in enumerate(digits) if x), 3)
        if not (exact >= k and three_order(2 * a - 5 * s) >= len(e) and lam >= min(len(e), 3)):
            raise ValueError(f"precision or Iwasawa rank failure at {-absolute}")
        if exact == 3 and (len(e) != 2 or e[1] != 1):
            raise ValueError("fourth digit contradicts the certified shape")
        guarantee[k] += 1
        attained[k] += exact == k
        lambdas[(len(e), lam)] += 1
        detected[(lam == 2, exact == 3)] += 1
        higher = hecke.lambda_digits(s, read)
        invariant = len(higher) - 1
        if higher[:3] != digits or not higher[-1] or invariant != int(row["lambda3"]):
            raise ValueError(f"higher Iwasawa invariant mismatch at {-absolute}")
        growth = [hecke.tower_increment(layer, s, read) for layer in (1, 2)]
        if growth != [int(row["first_growth"]), int(row["second_growth"])] or growth[1] != invariant:
            raise ValueError(f"tower growth mismatch at {-absolute}")
        characters[(len(e), invariant)] += 1
        if invariant - len(e) <= 1 and growth[0] == invariant:
            full_rules[len(e)] += 1
        # Evaluate all nonempty sets of available nodes at this field.
        node_values = []
        for exponent in range(1, 16, 2):
            count = 1 if exponent == 1 else len(hecke.cusp_hecke_polynomial(2*(exponent+1)))
            values = [read(exponent, 9**j) for j in range(count)]
            if None in values:
                continue
            node_values.append((Fraction(1, 4**exponent)-1, hecke.half_mirror(exponent, values)))
        for n in range(1, len(node_values) + 1):
            for subset in combinations(node_values, n):
                nodes = [x for x, _ in subset]
                vals = [y for _, y in subset]
                coefficient, loss = hecke.valued_difference([Fraction(0)] + nodes, [Fraction(s)] + vals)
                m = min(three_order(x.numerator) for x in nodes)
                extra = sum(min(v, m) for v in e[n:])
                if extra + loss > 14 or three_order(coefficient.numerator) - three_order(coefficient.denominator) < extra:
                    raise ValueError(f"multinode shape bound failed for {-absolute} and {nodes}")
                profiled += 1
        if len(e) >= 3 or all(v >= 2 for v in e) or absolute == min(norms):
            examples.append((absolute, factors, s, a, b, k, exact, digits))
    print("Guaranteed powers", sorted(guarantee.items()), "exactly attained", sorted(attained.items()))
    print("(rank, min(lambda, 3))", sorted(lambdas.items()))
    print("(lambda=2, exact shape from fourth digit)", sorted(detected.items()))
    print("Exact (rank, lambda)", sorted(characters.items()), "full tower types", sorted(full_rules.items()))
    print("Shape-dependent multinode tests from the computed divisor sums", profiled)
    for sample in examples:
        print("Field", *sample)
    print("PASS 46 field-dependent congruences, exact Iwasawa invariants and both growth increments")


def jacobi(a, d):
    sign = 1
    a %= d
    while a:
        while a % 2 == 0:
            a //= 2
            if d % 8 in (3, 5):
                sign *= -1
        if a % 4 == d % 4 == 3:
            sign *= -1
        a, d = d % a, a
    return sign if d == 1 else 0


def direct_checks():
    # Independent generalized Bernoulli values against exact integer divisor sums.
    fields = [d for d in range(13, 430, 24) if all(d % (j*j) for j in range(2, isqrt(d)+1))]
    checks = 0
    for d in fields:
        for i in range(1, 16, 2):
            k = i + 1
            count = 1 if i == 1 else len(hecke.cusp_hecke_polynomial(2*k))
            moments = []
            for j in range(count):
                N = 9**j * d
                total = 0
                for b in range(1, isqrt(N-1) + 1, 2):
                    m = (N - b*b) // 4
                    for u in range(1, isqrt(m) + 1):
                        if m % u == 0:
                            total += u**i + (0 if u*u == m else (m//u)**i)
                moments.append(total)
            bern = [comb(k, j) * hecke.bernoulli(j) * d**j for j in range(k+1)]
            L = -sum(jacobi(a, d) * sum(x * a**(k-j) for j, x in enumerate(bern))
                     for a in range(1, d+1)) / (d*k)
            if hecke.half_mirror(i, moments) != (1-3**i) * L / 2:
                raise ValueError(f"Hecke projection at field {d}, exponent {i}")
            checks += 1
    print("PASS exact divisor projections against the generalized Bernoulli formula", checks)


def regenerate():
    folder = Path(__file__).resolve().parent
    source = folder / "check-shape-mirror-sums.cpp"
    table = rows(folder / "ShapeMirrorSums.tsv")
    with TemporaryDirectory() as temp:
        exe = Path(temp) / "mirror-sums"
        subprocess.run(["c++", "-std=c++17", "-O3", "-Wall", "-Wextra", "-Werror",
                        str(source), "-o", str(exe)], check=True)
        for scale, powers in [(1, range(1, 16, 2)), (3, range(5, 16, 2)), (9, range(11, 16, 2))]:
            active = [d for d, row in table.items() if row[f"M{powers[0]}_at_{scale**2}d_mod_4782969"]]
            result = subprocess.run([str(exe), str(scale), "14", *map(str, powers)],
                                    input="".join(f"{d}\n" for d in active), capture_output=True,
                                    text=True, check=True)
            raw = list(csv.DictReader(result.stdout.splitlines(), delimiter="\t"))
            if [int(row["absD"]) for row in raw] != active:
                raise ValueError("sieve returned the wrong discriminant list")
            for d, row in zip(active, raw):
                if any(table[d].get(key) != value for key, value in row.items()):
                    raise ValueError(f"sieve mismatch at discriminant {-d}, scale {scale}")
            print("PASS independent raw recomputation at scale", scale, "for", len(active), "fields")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--recompute", action="store_true", help="rebuild the C++17 sieve and reproduce every stored moment")
    args = parser.parse_args()
    direct_checks()
    verify()
    if args.recompute:
        regenerate()
