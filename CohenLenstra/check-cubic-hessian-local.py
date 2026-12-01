"""Verify the joint local masses of integer-matrix cubics by full residue counts."""

from collections import Counter
from fractions import Fraction as Q


def check_prime(p):
    modulus = 16 if p == 2 else p**2
    totals = Counter()
    good = Counter()
    common = Counter()
    splitting = Counter()
    discriminants = Counter()
    for A in range(modulus):
        branch = 0 if A % p else (1 if A % (p * p) else 2)
        for B in range(modulus):
            for C in range(modulus):
                a = B * B - A * C
                for E in range(modulus):
                    b = B * C - A * E
                    c = C * C - B * E
                    disc = b * b - 4 * a * c
                    totals[branch] += 1
                    if p == 2:
                        if disc % 4 == 1:
                            kind = "split" if disc % 8 == 1 else "inert"
                        elif disc % 16 in (8, 12):
                            kind = "ram8" if disc % 16 == 8 else "ram12"
                        else:
                            continue
                    else:
                        if disc % (p * p) == 0:
                            continue
                        if disc % p == 0:
                            kind = "ram"
                        else:
                            kind = "split" if pow(disc, (p - 1) // 2, p) == 1 else "inert"
                    good[branch] += 1
                    discriminants[disc % modulus] += 1
                    splitting[branch, kind] += 1
                    both = A % p == 0 and B % p == 0
                    assert both == (a % p == 0 and disc % p == 0)
                    if both:
                        assert branch == 1 and a % (p * p) != 0 and C % p
                        common[branch] += 1
    unit = 1 - Q(1, p)
    accepted = 1 - Q(2, p*p) + Q(1, p**3)
    unit_b = unit * (1 - Q(1, p*p))
    for branch, mass in enumerate((accepted, unit_b + unit / p, unit_b)):
        assert Q(good[branch], totals[branch]) == mass
        assert Q(common[branch], totals[branch]) == (unit / p if branch == 1 else 0)
        ram = (Q(p-1, p*p+p-1), Q(2*p-1, p*p+p-1), Q(1, p+1))[branch]
        for kind in ("split", "inert"):
            assert Q(splitting[branch, kind], good[branch]) == (1 - ram) / 2
        for kind in (("ram8", "ram12") if p == 2 else ("ram",)):
            assert Q(splitting[branch, kind], good[branch]) == ram / (2 if p == 2 else 1)
    count = sum(good.values())
    assert Q(count, modulus**4) == (1 - Q(1, p*p))**2
    assert Q(sum(common.values()), count) == Q(1, (p+1)**2)
    assert Q(good[2], count) == Q(1, p * (p+1))
    expected_fiber = Q(3, 2) if p == 2 else (1 - Q(1, p*p))
    assert all(Q(n, modulus**3) == expected_fiber for n in discriminants.values())
    for shift in range(modulus):
        # Two independent vectors with prescribed difference in their discriminants.
        pairs = sum(n * discriminants[(t + shift) % modulus]
                    for t, n in discriminants.items())
        if p == 2:
            allowed = 2 if shift % 2 else {0: 6, 4: 5, 8: 4, 12: 5}.get(shift, 0)
        else:
            allowed = modulus - (1 if shift == 0 else 2)
        assert Q(pairs, modulus**7) == expected_fiber**2 * Q(allowed, modulus)
    print(f"p={p}, modulus={modulus}, cells={modulus**4}, accepted={count}, "
          f"common={sum(common.values())}, square conductor={good[2]}")
    return modulus**4


def verify_two_squareclasses():
    # Modulo 64, each fundamental residue fixes the squareclass of its odd part.
    mod = 64
    counts = [0] * mod
    for A in range(mod):
        for B in range(mod):
            for C in range(mod):
                a = B * B - A * C
                # The discriminant as a quadratic polynomial in E.
                constant = (B*C)**2 - 4*a*C*C
                linear = 4*a*B - 2*A*B*C
                for E in range(mod):
                    counts[(constant + (linear + A*A*E)*E) % mod] += 1
    allowed = [t for t in range(mod) if t % 4 == 1 or t % 16 in (8, 12)]
    assert len(allowed) == 24
    assert all(counts[t] == 3 * mod**3 // 2 for t in allowed)
    print(f"PASS all {len(allowed)} fundamental residues modulo 64, "
          f"{counts[allowed[0]]} coefficient vectors per residue")


if __name__ == "__main__":
    cells = sum(check_prime(p) for p in (2, 3, 5, 7))
    print(f"PASS cubic Hessian local masses in {cells} residue cells")
    verify_two_squareclasses()
