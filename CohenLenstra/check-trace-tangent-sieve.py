"""Verify complete local Fourier sums exactly, with no complex floating-point arithmetic."""

from collections import Counter
from fractions import Fraction
from pathlib import Path
from runpy import run_path


quartic = run_path(str(Path(__file__).with_name("check-trace-index-sieve.py")))["quartic"]


def phase_if_nonzero(k, ell, q, h):
    norm = k*k + k*ell + ell*ell
    if k*ell*(k+ell)*norm % q == 0:
        return None
    modulus = q*q
    return 3*h*k*ell*(k+ell)*pow(norm, -1, modulus) % modulus


def check_spectrum(q, h):
    modulus = q*q
    roots = [(m, n) for m in range(modulus) for n in range(modulus)
             if quartic(m, n, h) % modulus == 0]
    chi = 1 if q % 3 == 1 else -1
    assert len(roots) == 4*q*q - (chi+3)*q
    counts = Counter()
    for k in range(modulus):
        for ell in range(modulus):
            if k % q == 0 and ell % q == 0:
                continue
            histogram = [0]*modulus
            for m, n in roots:
                histogram[(k*m + ell*n) % modulus] += 1
            phase = phase_if_nonzero(k, ell, q, h)
            if phase is not None:
                histogram[phase] -= q
            # A polynomial of degree below q^2 vanishes at a primitive q^2-th root
            # precisely when it is a multiple of 1+X^q+...+X^((q-1)q).
            assert histogram == histogram[:q]*q, (q, h, k, ell, phase)
            counts["zero" if phase is None else "nonzero"] += 1
    assert counts["nonzero"] == (q-chi-3)*(q-1)*q*q
    return counts


def check_triangular_weights():
    cases = 0
    for q in (5, 7, 11):
        modulus = q*q
        for radius in (1, q-1, q, q+1, modulus//2, modulus):
            weights = Counter()
            for a in range(2*radius+1):
                for b in range(2*radius+1):
                    weights[a-b] += 1
            assert all(weights[i] >= radius+1 for i in range(-radius, radius+1))
            total_mass = sum(weights.values())
            assert total_mass == (2*radius+1)**2
            zero_mass = sum(w for i, w in weights.items() if i % modulus == 0)
            subgroup_mass = sum(w for i, w in weights.items() if i % q == 0)
            assert Fraction(zero_mass, radius+1) <= 2*(1+Fraction(4*radius, modulus))
            assert Fraction(subgroup_mass, q*(radius+1)) <= 2*(1+Fraction(4*radius,q))/q
            cases += 1
    return cases


def check_phase_levels():
    cases = 0
    for q in (5, 7, 11, 13, 17, 19, 23):
        observed = {r: set() for r in range(1, q)}
        for k in range(q):
            for ell in range(q):
                phase = phase_if_nonzero(k, ell, q, 1)
                if phase is not None:
                    observed[phase % q].add((k, ell))
        for r, points in observed.items():
            parametrized = set()
            for u in range(1, q-1):
                if (1+u+u*u) % q == 0:
                    continue
                k = r*(1+u+u*u)*pow(3*u*(1+u), -1, q) % q
                parametrized.add((k, u*k % q))
            assert points == parametrized
            cases += 1
    return cases


def cube_eighth_moment(d, q):
    pair_sums = Counter(x**3+y**3 for x in range(1, d+1) for y in range(1, d+1))
    four_sums = Counter()
    for left, a in pair_sums.items():
        for right, b in pair_sums.items():
            four_sums[left+right] += a*b
    residues = Counter()
    for n, count in four_sums.items():
        residues[n % (q*q)] += count
    return sum(count**2 for count in four_sums.values()), sum(count**2 for count in residues.values())


if __name__ == "__main__":
    total = Counter()
    for prime, h in ((5, 1), (7, 8), (11, 9), (13, 27)):
        cases = check_spectrum(prime, h)
        total.update(cases)
        print(f"q={prime}, h={h}: {cases['nonzero']} single phases, {cases['zero']} zero sums")
    assert phase_if_nonzero(1, 1, 5, 1) == 2
    boundary = Fraction(11, 26)
    assert Fraction(7, 12) + Fraction(29, 30)*boundary == Fraction(129, 130)
    assert Fraction(1, 12) + Fraction(13, 6)*boundary == 1
    boxes = check_triangular_weights()
    levels = check_phase_levels()
    for d, q in ((3, 11), (5, 23), (6, 31), (8, 47)):
        assert q*q > 4*d**3
        integer_count, modular_count = cube_eighth_moment(d, q)
        assert integer_count == modular_count
    integer_count, modular_count = cube_eighth_moment(8, 7)
    assert modular_count > integer_count
    averaged_boundary = Fraction(91, 214)
    assert Fraction(5, 96) + Fraction(107, 48)*averaged_boundary == 1
    assert Fraction(5, 96) + Fraction(107, 48)*Fraction(17, 40) == Fraction(1919, 1920)
    print(f"All {total.total():,} primitive frequencies passed; {total['nonzero']:,} were nonzero.")
    print(f"Checked {boxes} triangular majorants. Endpoint exponents are 129/130 and 1.")
    print(f"All {levels} nonzero phase levels matched their rational parametrization.")
    print(f"Four modular eighth moments matched integer counts; the wraparound control gave {modular_count} against {integer_count}.")
    print("The denominator-averaged threshold is 91/214; at exponent 17/40 the largest power is 1919/1920.")
