"""Reproduce the prime witnesses, four character lifts and local splitting factors."""

import argparse
import csv
import io
import json
import subprocess
import sys
from collections import Counter
from fractions import Fraction
from math import gcd
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
from check_sextic_full_groups import primes_through, read_table

FIELDS = ("absD", "first_common", "first_noncube", "first_cube_non_ninth",
          "lift_2", "lift_5", "lift_sum", "lift_difference", "cubic1_slope",
          "order_2", "order_5", "quotient_order_2", "quotient_order_5")


def checked_witnesses(cases):
    commands = ["default(factor_proven,1);", 'read("check-trace-form-classes.gp");',
                'read("sextic_prime_witness.gp");']
    for case in cases:
        # All group and form entries were parsed and checked as integers.
        args = ",".join(map(str, (case.A, case.s, case.v, case.orders, case.forms)))
        commands.extend((f"row=sextic_marked_witness({args});",
                         f'if(sextic_check_images({args},row)!=1,error("power subgroups"));',
                         "print(row);"))
    commands.append('print("DONE")')
    run = subprocess.run(["gp", "-fq", "-s", "512M"], input="\n".join(commands)+"\n",
                         cwd=HERE, text=True, capture_output=True, check=True)
    lines = run.stdout.splitlines()
    if run.stderr.strip() or len(lines) != len(cases)+1 or lines[-1] != "DONE":
        raise RuntimeError("Independent PARI checks failed: " + run.stderr[-1200:])
    rows = []
    for case, line in zip(cases, lines[:-1], strict=True):
        A, common, extra, higher, lifts, slope, orders, quotient = json.loads(line)
        assert A == case.A and len(lifts) == 4 and len(orders) == len(quotient) == 2
        assert slope in (1, 2) and min(lifts) >= 1
        assert (extra > 0) == (sum(n % 3 == 0 for n in case.orders) > 2)
        assert (higher > 0) == (case.orders[0] % 9 == 0)
        assert all(q % 3 == 0 and n % q == 0 for n, q in zip(orders, quotient))
        row = [A, common, extra, higher, *lifts, slope, *orders, *quotient]
        rows.append(dict(zip(FIELDS, row, strict=True)))
    return rows


def summarize(rows):
    groups = Counter((bool(r["first_noncube"]), bool(r["first_cube_non_ninth"])) for r in rows)
    assert groups == {(False, False): 4464, (True, False): 914,
                      (False, True): 3135, (True, True): 659}
    print("Fields by (extra rank, higher factor):", sorted(groups.items()))
    lift_counts = Counter(sum(r[name] >= 2 for name in FIELDS[4:8]) for r in rows)
    assert lift_counts == {0: 5806, 1: 3270, 4: 96}
    print("Among four marked lines, counts lifting to order nine:", sorted(lift_counts.items()))
    blind = [r for r in rows if max(r["order_2"], r["order_5"]) > 3
             and max(r["quotient_order_2"], r["quotient_order_5"]) == 3]
    assert len(blind) == 19
    print("Fields with a higher marked order invisible in the quotient:", len(blind))
    count_limits = (7, 13, 31, 97, 251, 499, 997)
    for label in ("first_common", "first_noncube", "first_cube_non_ninth", "either"):
        def witness(r):
            if label == "either":
                return min((p for p in (r["first_noncube"], r["first_cube_non_ninth"]) if p),
                           default=0)
            return r[label]
        present = [(witness(r), r["absD"]) for r in rows if witness(r)]
        counts = [sum(p <= limit for p, _ in present) for limit in count_limits]
        prime, discr = max(present)
        expected = {"first_common": (9172, 1019), "first_noncube": (1573, 1237),
                    "first_cube_non_ninth": (3794, 4493), "either": (4708, 1237)}
        assert (len(present), prime) == expected[label]
        print(label, "counts through", count_limits, "=", counts, "max", prime, "at", -discr)


def first_two_local_tests(cases, rows):
    for q, expected in ((7, (537, 179, 110, 287)), (13, (259, 87, 53, 128))):
        counts = Counter()
        for case, row in zip(cases, rows, strict=True):
            first = row["first_common"] == q
            assert first == (case.v % q == 0 and (q == 7 or case.v % 7 != 0))
            if first:
                n, h = row["first_noncube"], row["first_cube_non_ninth"]
                if n == q:
                    tag = "noncube"
                elif h == q:
                    tag = "higher"
                elif n or h:
                    tag = "other_ninth"
                else:
                    tag = "elementary"
                counts[tag] += 1
        observed = tuple(counts[k] for k in ("elementary", "other_ninth", "noncube", "higher"))
        assert observed == expected
        print("First prime", q, "(elementary, ninth in larger group, noncube, cube outside ninth)",
              observed)


def sextic(s, v):
    return s**6 - 56*s**3*v**3 + 676*v**6


def roots(z_values, a, b, p):
    return sum((z**3 - 3*a*z - b) % p == 0 for z in z_values)


def legendre(n, p):
    value = pow(n % p, (p-1)//2, p)
    return -1 if value == p-1 else value


def local_factor(p):
    if p <= 5:
        return Fraction()
    directions = [(s, 1) for s in range(p)] + [(1, 0)]
    common, branch, quadratic = set(), 0, 0
    totals = [0]*4
    for s, v in directions:
        P = sextic(s, v)
        char = legendre(-3*P, p)
        pairs = ((s*v, s**3-26*v**3), (3*s*v, s**3+26*v**3),
                 (3*v**2, s**3-28*v**3), (3*s**2, 28*s**3-676*v**3))
        counts = [roots(range(p), a, b, p) for a, b in pairs]
        both = counts[:2] == [3, 3]
        if both:
            common.add((s, v))
        branch += char == 0
        quadratic += 1+char
        totals = [n+c for n, c in zip(totals, counts)]
        if p != 13:
            assert 18*both == 1+char+2*(sum(counts)-4)-9*(char == 0), (p, s, v)
    if p in (7, 11, 13):
        assert common == (set() if p == 11 else {(1, 0)})
    if p != 13:
        assert (quadratic-p-1)**2 <= 16*p
        assert all((n-p-1)**2 <= 4*p for n in totals)
        assert (18*len(common)-p-1+9*branch)**2 <= 400*p
        if p % 3 == 2:
            assert quadratic == totals[2] == totals[3] == p+1
            assert branch == 1+legendre(3, p)
        factor = Fraction(len(common)*p, (p+1)*p-branch)
    else:
        assert branch == 1 and (0, 1) not in common
        factor = Fraction(len(common), 13)
    if p in (7, 11, 13):
        # Count primitive pairs modulo p^2 directly, without weights by direction.
        allowed = marked = 0
        for a in range(p*p):
            for b in range(p*p):
                if (a % p or b % p) and sextic(a, b) % (p*p):
                    direction = (a*pow(b, -1, p) % p, 1) if b % p else (1, 0)
                    allowed += 1
                    marked += direction in common
        assert Fraction(marked, allowed) == factor
    return factor


def local_distribution():
    tail = Fraction(1)
    for p in primes_through(131):
        factor = local_factor(p)
        tail *= 1-factor
        if p in (7, 13, 31, 97, 131):
            print("prime", p, "local factor", factor, "limiting Pr(first common <= p)",
                  f"{float(1-tail):.8f}")
    print("PASS pointwise curve identities at every good prime through 131")


def jacobian_bounds():
    """Count points on w^2=-3P over two finite fields and compare to PARI Frobenius."""
    expected = {5: (6, 28, 27), 7: (4, 52, 27), 11: (12, 166, 144)}
    gp_code = []
    computed = []
    for q, reference in expected.items():
        nonsquare = next(u for u in range(2, q) if legendre(u, q) == -1)
        # Represent F_(q^2) by a+b*sqrt(nonsquare) and enumerate all its squares.
        def multiply(x, y):
            return ((x[0]*y[0]+nonsquare*x[1]*y[1]) % q,
                    (x[0]*y[1]+x[1]*y[0]) % q)
        values = [(a, b) for a in range(q) for b in range(q)]
        square_roots = Counter(multiply(y, y) for y in values)
        n2 = square_roots[(-3 % q, 0)]  # points at infinity
        for x in values:
            cube = multiply(x, multiply(x, x))
            sixth = multiply(cube, cube)
            rhs = (-3*(sixth[0]-56*cube[0]+676) % q, -3*(sixth[1]-56*cube[1]) % q)
            n2 += square_roots[rhs]
        base_roots = Counter(y*y % q for y in range(q))
        n1 = base_roots[-3 % q] + sum(base_roots[-3*sextic(x, 1) % q] for x in range(q))
        assert (n1*n1+n2) % 2 == 0
        order = (n1*n1+n2)//2-q
        assert (n1, n2, order) == reference
        trace = q+1-n1
        quadratic = (trace*trace - (q*q+1-n2))//2
        computed.append([q, [1, -trace, quadratic, -q*trace, q*q], order])
        gp_code.append(f"P=hyperellcharpoly(Mod(-3,{q})*(x^6-56*x^3+676));"
                       f"print([{q},Vec(P),subst(P,x,1)]);")
    run = subprocess.run(["gp", "-fq"], input="\n".join(gp_code)+"\n",
                         capture_output=True, text=True, check=True)
    if run.stderr.strip() or [json.loads(line) for line in run.stdout.splitlines()] != computed:
        raise RuntimeError("Jacobian count disagrees with PARI Frobenius: " + run.stderr[-600:])
    assert gcd(expected[5][2], expected[11][2]) == 9 and expected[7][2] % 5
    print("PASS (q, #C(F_q), #C(F_q^2), #Jac(F_q)):",
          [(q, *row) for q, row in expected.items()])


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write-new", type=Path, help="write the checked TSV to a new path")
    options = parser.parse_args()
    # Reproduce the complete group certificates, including the unconditional index bound.
    prior = subprocess.run([sys.executable, "-I", "-B", str(HERE/"check_sextic_full_groups.py")],
                           cwd=HERE, text=True, capture_output=True, check=True)
    if prior.stdout.splitlines()[-1] != "PASS 9172 complete class groups and full residues":
        raise RuntimeError("Incomplete class-group verification")
    print(prior.stdout.splitlines()[-1], flush=True)
    cases = read_table(HERE/"SexticFullGroups.tsv", False)
    rows = checked_witnesses(cases)
    summarize(rows)
    first_two_local_tests(cases, rows)
    local_distribution()
    jacobian_bounds()
    output = io.StringIO(newline="")
    writer = csv.DictWriter(output, fieldnames=FIELDS, delimiter="\t", lineterminator="\n")
    writer.writeheader()
    writer.writerows(rows)
    if options.write_new:
        with options.write_new.open("x", encoding="utf-8", newline="") as stream:
            stream.write(output.getvalue())
    else:
        assert (HERE/"SexticPrimeWitnesses.tsv").read_text(encoding="utf-8") == output.getvalue()
    print("PASS 9172 rows, independent power images, lift obstructions and local factors")


if __name__ == "__main__":
    main()
