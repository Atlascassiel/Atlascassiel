"""Finite checks of cubic descent. Run python -I -B check-cubic-descent.py."""
from collections import Counter
from fractions import Fraction as Q
from itertools import product
from math import gcd, lcm
import json


def value(f, x, y):
    a, b, c, d = f
    return a*x**3 + b*x*x*y + c*x*y*y + d*y**3


def strong_ball(co, r, m, n):
    # Expand f(r*y + m*x, y). Values at y=1 alone can be misleading at 2.
    a, b, c, _ = co
    coeffs = (value(co, r, 1), m*(3*a*r*r+2*b*r+c),
              m*m*(3*a*r+b), m**3*a)
    return all(d % n == 0 for d in coeffs)


def recursive_balls(co, q, e):
    """Use reduction degree and multiplicity, without testing every residue."""
    if e <= 0:
        return [(0, 1)]
    if all(x % q == 0 for x in co):
        return recursive_balls(tuple(x//q for x in co), q, e-1)
    a, b, c, d = co
    deg = max(i for i, x in enumerate(reversed(co)) if x % q)
    ans = []
    for r in range(q):
        if value(co, r, 1) % q:
            continue
        coeff = (value(co, r, 1), 3*a*r*r+2*b*r+c, 3*a*r+b, a)
        multiplicity = min(i for i, x in enumerate(coeff) if x % q)
        inner = tuple(x*q**i for i, x in enumerate(coeff))[::-1]
        children = recursive_balls(inner, q, e)
        assert len(children) <= multiplicity
        ans.extend((r+q*u, q*m) for u, m in children)
    assert len(ans) <= deg
    return ans


def cover(f, q, e):
    """Build a cover by maximal coefficientwise balls in two projective charts."""
    if e <= 0:
        return [(1, 0, 1, False)]
    n = q**e
    ans = []
    for flip in (False, True):
        co = f[::-1] if flip else f
        roots = {u for u in range(n) if value(co, u, 1) % n == 0}
        balls = []
        while roots:
            r = min(roots)
            m = 1
            while not strong_ball(co, r, m, n):
                m *= q
            balls.append((1, r % m, m, flip))
            roots.difference_update(range(r % m, n, m))
        assert len(balls) <= 3
        lifted = recursive_balls(co, q, e)
        assert sorted(lifted) == sorted((r, m) for _, r, m, _ in balls)
        ans.extend(balls)
    ans.extend((q*s, r, m, flip) for s, r, m, flip in cover(f, q, e-3))
    return ans


def contains(ball, x, y):
    s, r, m, flip = ball
    if flip:
        x, y = y, x
    return x % s == y % s == 0 and (x-r*y) % (s*m) == 0


def binary():
    runs = points = admitted = max_balls = 0
    forms = [(1, 0, 0, -1), (1, 3, 3, 1), (2, -1, 3, 0), (0, 1, -1, 0),
             (2, 0, 0, 12), (0, 0, 0, 0), (1, -3, 2, 0), (0, 0, 3, 0)]
    for q, e in [(2, 3), (2, 7), (3, 3), (3, 5), (5, 3), (7, 2), (11, 2)]:
        n = q**e
        for f in forms:
            runs += 1
            balls = cover(f, q, e)
            assert len(balls) <= 1+6*((e+2)//3)
            max_balls = max(max_balls, len(balls))
            for x, y in product(range(n), repeat=2):
                actual = value(f, x, y) % n == 0
                assert actual == any(contains(b, x, y) for b in balls)
                points += 1
                admitted += actual
    return dict(runs=runs, residue_pairs=points, admitted=admitted,
                largest_cover=max_balls)


def density():
    tests = 0
    largest = Q(0)
    for q, e in [(2, 6), (3, 4), (5, 2), (7, 2), (11, 2)]:
        n = q**e
        for a, b in product((1, -1, q, -q*q, q**3, n), repeat=2):
            vals = Counter(a*x**3 % n for x in range(n))
            total = sum(vals[-b*y**3 % n] for y in range(n))
            v = gcd(n, gcd(a, b))
            u = 1
            while u**3 < n//v:
                u *= q
            ratio = Q(total*u, n*n)
            assert ratio <= 3
            tests += 1
            largest = max(largest, ratio)
    return dict(forms=tests, max_density_times_rounded_root=str(largest))


def equation(j, t, a, b, c, v, x, y, z):
    return j*(a*b*c-v**3)-t*(a*x**3+b*y**3+c*z**3-3*v*x*y*z)


def nonzero(h):
    return [i for i in range(-h, h+1) if i]


def projected():
    # Count exactly, retaining tuples with determinant zero.
    stats = Counter()
    vals = range(-3, 4)
    for a, b, j, t in product(nonzero(3), nonzero(3), nonzero(2), nonzero(2)):
        for v, x, y, z in product(vals, repeat=4):
            stats['projections'] += 1
            P = j*a*b-t*z**3
            G = j*v**3+t*a*x**3+t*b*y**3-3*t*v*x*y*z
            if not G:
                if not (x or y or v):
                    kind = 'origin'
                elif not v:
                    kind = 'no_v'
                elif not x*y:
                    kind = 'one_zero'
                else:
                    kind = 'all_nonzero'
                    s = gcd(abs(v), gcd(x, y))
                    A, X, Y = v//s, x//s, y//s
                    g = gcd(t, A**3)
                    assert j % (abs(t)//g) == 0
                    g1 = gcd(Y**3, 3*A*X*Y)
                    g2 = gcd(g1, X**3)
                    assert gcd(g2, A) == 1
                    assert j % ((abs(t)//g)*g2) == 0
                stats['G_zero_'+kind] += 1
            if not z:
                L = lcm(a, b, j)
                g = gcd(j, gcd(t*a, t*b))
                assert L % g == 0 and P % L == 0
                stats['z_zero'] += 1
            if not P:
                stats['P_zero'] += 1
                if G:
                    continue
                candidates = nonzero(3)
            elif not G or G % P or abs(G//P) > 3:
                continue
            else:
                candidates = [G//P]
            for c in candidates:
                assert equation(j, t, a, b, c, v, x, y, z) == 0
                assert equation(j, t, b, c, a, v, y, z, x) == 0
                assert equation(j, t, c, a, b, v, z, x, y) == 0
                stats['solutions'] += 1
                stats['solutions_with_zero_determinant'] += a*b*c == v**3
                stats['solutions_with_zero_z'] += z == 0
                stats['solutions_with_zero_P'] += P == 0
    assert all(stats.values()) and len(stats) == 11
    return stats


def packing():
    """Integer split cubics. Test the exact factor bins and a half-size step."""
    tests = total = after = 0
    R = Q(1, 2)
    vectors = list(product(range(-24, 25), repeat=2))
    for forms in [((1, 0), (0, 1), (1, -1)), ((3, 2), (3, 2), (-1, 2))]:
        def factors(x, y):
            return [abs(a*x+b*y) for a, b in forms]
        for P in [1, 2, 7]:
            # On x,y both divisible by P the entire cubic is divisible by P.
            points = [(x, y) for x, y in vectors if x % P == y % P == 0]
            for limit in [15, 63, 255]:
                bins = Counter()
                for x, y in points:
                    u, v, w = factors(x, y)
                    if 0 < u*v*w <= P*limit:
                        bins[tuple(1 << (f-1).bit_length() for f in (u, v, w))] += 1
                for (a, b, c), old in bins.items():
                    assert a*b*c <= 8*P*limit
                    small = 0
                    for x, y in points:
                        if max(abs(x), abs(y)) > 6:
                            continue
                        u, v, w = factors(x, y)
                        if 4*u <= a and 4*v <= b and 4*w <= c:
                            assert u*v*w % P == 0 and 8*u*v*w <= P*limit
                            small += 1
                    assert old <= (1+4/R)**2*small
                    total += old
                    after += small
                    tests += 1
    return dict(bins=tests, input_points=total, smaller_points_with_multiplicity=after)


def exponents(eps, loss):
    nu = eps/100
    sigma = eps/100
    u = 1-eps+nu
    a = 1-3*loss
    h = u-2*loss
    t = 1+nu-u
    j = 2*u+nu-1
    cap = 2*nu+2*a+2*u
    assert min(a, h, t, j) >= 0
    terms = dict(origin=2*a+t+j+h, P_zero=t+3*h+a,
                 full=t+3*h+a, diagonal=t+a+2*h+j,
                 zero_v=a+2*h+t+j, zero_one=a+2*h+t+j+(a+t-j)/3,
                 nonzero_first=j+a+2*h, nonzero_second=j+2*a+h)
    assert all(e <= cap for e in terms.values())
    bound = cap+6*loss+6*sigma
    assert bound == 4-2*eps+10*nu and bound <= 4-eps
    assert cap-6*sigma == 2*nu+2*(a-3*sigma)+2*u
    return dict(epsilon=str(eps), scale_loss=str(loss), cap=str(cap),
                after_iteration=str(bound), costs={k: str(v) for k, v in terms.items()})


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Checks require assertions")
    bad = (1, -3, 2, 0)
    assert all(value(bad, r, 1) % 2 == 0 for r in (0, 1))
    assert value(bad, 4, 0) % 128 == 64 and not strong_ball(bad, 0, 1, 2)
    result = dict(packing=packing(), binary=binary(), diagonal=density(), count=projected(),
                  vertices=[exponents(e, loss) for e, loss in
                            product([Q(0), Q(1, 100)], [Q(0), Q(1, 3)])])
    print(json.dumps(result, indent=2, sort_keys=True))
