"""Exact finite identities for OneConic.md. Run python -I -B check-one-conic.py."""
from collections import Counter, defaultdict
from itertools import product, combinations_with_replacement
from math import factorial, prod, gcd
import json

if not __debug__:
    raise SystemExit("Run without -O")


def character_table(p):
    return [0 if x == 0 else (1 if pow(x, (p-1)//2, p) == 1 else -1)
            for x in range(p)]


def full_moments():
    count = even = odd = 0
    totals = {}
    for p in [5, 7, 11, 17, 23, 31]:
        field = range(p)
        chi = character_table(p)
        g = chi.index(-1)
        for length, r in [(3, 2), (4, 3)]:
            direct_moment = sum(sum(chi[(k*k+2*k*s+z) % p]
                                    for k in range(1, length+1))**(2*r)
                                for s, z in product(field, repeat=2))
            rebuilt = 0
            for shifts in combinations_with_replacement(range(1, length+1), 2*r):
                freq = Counter(shifts)
                mult = factorial(2*r)//prod(factorial(v) for v in freq.values())
                direct = sum(prod(chi[(k*k+2*k*s+z) % p] for k in shifts)
                             for s, z in product(field, repeat=2))
                split = sum(prod(chi[(k-a) % p] for k in shifts) for a in field)
                # In F_p[sqrt(g)] use chi_{p^2}(z) = chi_p(Norm(z)).
                extension = sum(prod(chi[((k-a)**2-g*b*b) % p] for k in shifts)
                                for a, b in product(field, repeat=2))
                assert 2*direct == split**2+extension
                if any(n % 2 for n in freq.values()):
                    assert split**2 <= (len(freq)-1)**2*p
                    assert abs(extension) <= (len(freq)-1)*p
                    odd += 1
                else:
                    assert split == p-len(freq) and extension == p*p-len(freq)
                    even += 1
                count += 1
                rebuilt += mult*direct
            assert rebuilt == direct_moment
            totals[f'{p}:{length}:{2*r}'] = direct_moment
    return dict(multisets=count, diagonal=even, off_diagonal=odd, moments=totals)


def box(lengths):
    return product(*(range(-z, z+1) for z in lengths))


def vector(t):
    # Q in a skew integral basis with a nondegenerate first coordinate plane.
    x, y, z = t
    return x+2*y+3*z, x+y+z, x+2*z


def polar(a, b):
    x, y, z = vector(a)
    u, v, w = vector(b)
    return x*u - 2*(y*w+z*v)


def form(t):
    return polar(t, t)


def combine(a, x, b, y):
    return tuple(a*u+b*v for u, v in zip(x, y))


def normal(u, v):
    a, b, c = u
    x, y, z = v
    return b*z-c*y, c*x-a*z, a*y-b*x


def dot(u, v):
    return sum(a*b for a, b in zip(u, v))


axes = [(1, 0, 0), (0, 1, 0), (0, 0, 1)]


def collisions():
    counts = Counter()
    rows = []
    e1, e2, _ = axes
    for p, widths, short in [(101, (4, 3, 1), (1, 1, 1)),
                             (103, (7, 5, 0), (1, 1, 0)),
                             (211, (6, 3, 2), (2, 1, 1))]:
        chi = character_table(p)
        assert (form(e1)*form(e2)-polar(e1, e2)**2) % p
        points = list(box(widths))
        scales = range(3, 6)
        energies = []
        for u in box(short):
            if form(u) % p == 0 or polar(u, e1) % p == 0:
                continue
            buckets = defaultdict(list)
            direct = 0
            for x, a in product(points, scales):
                inv = pow(a, -1, p)
                key = polar(x, u)*inv % p, form(x)*inv**2 % p
                buckets[key].append((x, a))
                direct += sum(chi[form(combine(1, x, k*a, u)) % p] for k in range(1, 5))
                counts['point_scale_shift'] += 4
            grouped = sum(len(bucket)*sum(chi[(z+2*k*s+k*k*form(u)) % p]
                                          for k in range(1, 5))
                          for (s, z), bucket in buckets.items())
            assert direct == grouped
            energy = sum(len(b)**2 for b in buckets.values())
            energies.append(energy)
            actual = 0
            for bkt in buckets.values():
                for (x, a), (y, b) in product(bkt, repeat=2):
                    actual += 1
                    h = combine(b, x, -a, y)
                    assert polar(u, h) % p == 0
                    assert (2*b*polar(h, x)-form(h)) % p == 0
                    if not any(h):
                        counts['h_zero'] += 1
                    elif all(polar(h, e) % p == 0 for e in [e1, e2]):
                        assert h[2] % p and polar(h, axes[2]) % p
                        counts['base_normal'] += 1
                    else:
                        assert h[1] % p or h[2] % p
                        counts['other'] += 1
            assert energy == actual
        rows.append(dict(p=p, points=len(points), shifts=len(energies),
                         least_energy=min(energies), greatest_energy=max(energies)))
    return dict(counts=counts, examples=rows)


def plane_counts():
    stats = Counter()
    normal_tests = 0
    for p, widths in [(31, (5, 4, 2)), (97, (4, 3, 2)), (107, (6, 4, 1))]:
        points = list(box(widths))
        for h in box([2*w for w in widths]):
            if not any(h):
                continue
            b = tuple(polar(h, e) % p for e in axes)
            assert any(b)
            kernel = [v for v in points if dot(b, v) % p == 0 and any(v)]
            size = len(kernel)+1
            if not kernel:
                stats[0] += 1
                continue
            n = next((normal(kernel[0], v) for v in kernel if any(normal(kernel[0], v))), None)
            if n is None:
                stats[1] += 1
                continue
            if any(dot(n, v) for v in kernel):
                stats[3] += 1
                assert (size-3)*p <= 48*prod(widths)
                continue
            stats[2] += 1
            n = tuple(a//gcd(*n) for a in n)
            for i, x in enumerate(n):
                assert abs(x)*(size-2) <= 8*prod(widths)//widths[i]
            if 2*widths[0]*widths[1] < p:
                normal_tests += 1
                assert all(v % p == 0 for v in normal(b, n))
    return dict(by_rank=dict(stats), primitive_normals=normal_tests)


def incidences():
    checks = Counter()
    for p in (5, 7, 11, 13, 17, 19):
        chi = character_table(p)
        for h in range(1, p):
            slopes = [(l, h*pow(l, -1, p) % p) for l in range(1, p)]
            for x, y, z in product(range(p), repeat=3):
                direct = sum((x+y*l+z*k) % p == 0 for l, k in slopes)
                if not (x or y or z):
                    assert direct == p-1
                    checks['origin'] += 1
                else:
                    assert direct == 1+chi[(x*x-4*h*y*z) % p]-(y == 0)-(z == 0)
                    checks['endpoint' if y*z == 0 else 'interior'] += 1
    return checks


if __name__ == '__main__':
    result = dict(incidences=incidences(), complete=full_moments(),
                  groupings=collisions(), planes=plane_counts())
    print(json.dumps(result, indent=2, sort_keys=True))
