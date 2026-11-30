"""Construct fixed local witnesses. Use --compose to check the two small fields with PARI/GP."""

import argparse
import os
import subprocess
from math import gcd, isqrt, prod
from pathlib import Path


def prime(n):
    return n >= 2 and all(n % d for d in range(2, isqrt(n)+1))


def prime_divisors(n):
    return [p for p in range(2, n+1) if n % p == 0 and prime(p)]


def find_row(order, side, occupied):
    radicand = -17 if side == 1 else 21
    divisors = prime_divisors(order)
    q = order+1
    while True:
        if q not in occupied and prime(q):
            for root in range(1, q):
                if (root*root-radicand) % q:
                    continue
                if side == 1:
                    ratio = (2+root)*pow(2-root, -1, q) % q
                else:
                    ratio = (root-2)*pow(root+2, -1, q) % q
                test = pow(ratio, (q-1)//order, q)
                if all(pow(test, order//p, q) != 1 for p in divisors):
                    return q, root, test
        q += order


def certificate(primes):
    occupied = {2, 3, 7, 17}
    rows = {}
    for p in primes:
        assert prime(p) and p % 2
        for side in (1, -1):
            row = find_row(p, side, occupied)
            rows[p, side] = row
            occupied.add(row[0])
    return rows


def witness(m, rows):
    assert m >= 3 and m % 2
    primes = sorted({p for p, _ in rows})
    remaining = m
    for p in primes:
        while remaining % p == 0:
            remaining //= p
    assert remaining == 1
    step = 8*17*prod(rows[p, 1][0] for p in primes)
    opposite = 3*7*prod(rows[p, -1][0] for p in primes)
    period = step*opposite
    rhs = (-step*pow(2, -1, opposite)-1)*pow(step, -1, opposite)
    start = 1 + step*(rhs % opposite)
    b = start + max(0, (2*m*step-start+period-1)//period)*period
    a = b+step
    assert gcd(a,b) == 1 and 2*m*step <= b < 2*m*step+period
    assert a % 8 == b % 8 and a % 17 == b % 17 and (a+b) % 21 == 0
    for (p, side), (q, root, expected) in rows.items():
        if m % p:
            continue
        t = a*pow(b, -1, q) % q
        u = pow(t, m, q)
        assert u == side % q and (root*root-u*u+19*u-1) % q == 0
        first = (u+1+root)*pow(21, (m-1)//2, q) % q
        second = (u-1+root)*pow(17, (m-1)//2, q) % q
        observed = tuple(pow(x*x % q, (q-1)//p, q) for x in (first, second))
        assert observed == ((expected, 1) if side == 1 else (1, expected))
    return a, b


def check_composition():
    source = Path(__file__).with_name("check-two-odd-classes.gp").read_text(encoding="utf-8")
    program = source.split("\ncurve_checks(", 1)[0]
    expected = []
    for m, discriminant in ((3, -733706857273552848705807794610020004),
                             (5, -106832584692514023941558492676461375854514862527010617287332)):
        a, b = witness(m, certificate([m]))
        program += f"\nodd_pair({m},17,{a},{b});\n"
        expected.append(f"D={discriminant} field classes={m*m} m-th powers principal, factor primes certified")
    result = subprocess.run([os.environ.get("GP", "gp"), "-qf"], input=program+"\nquit\n",
                            capture_output=True, text=True, check=True)
    if result.stderr.strip() or any(value not in result.stdout for value in expected):
        raise RuntimeError(result.stdout+result.stderr)
    print(result.stdout, end="")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--compose", action="store_true")
    args = parser.parse_args()
    for p in (3, 5, 7, 11, 13, 17, 19):
        rows = certificate([p])
        for r in (1, 2, 10, 1000):
            a, b = witness(p**r, rows)
            if r == 1:
                print(f"p={p} positive={rows[p,1]} negative={rows[p,-1]} a={a} b={b}")
        print(f"p={p} all residue tests passed at exponents 1,2,10,1000")
    rows = certificate([3, 5, 7])
    for m in (15, 21, 35, 105, 3**20*5**10*7**5):
        a,b = witness(m, rows)
        print(f"mixed order {m} passed all required residue tests with a={a}, b={b}")
    for m in (9, 15, 21, 25, 27, 35, 45, 105):
        plus = find_row(m, 1, {2,3,7,17})
        minus = find_row(m, -1, {2,3,7,17,plus[0]})
        print(f"full residue order {m} positive={plus} negative={minus}")
    if args.compose:
        check_composition()
