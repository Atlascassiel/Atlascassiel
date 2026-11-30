"""Verify the specialized Mestre points and the two residue certificates over Q."""

from fractions import Fraction
from math import gcd, lcm


def specialize(s):
    u = Fraction(-9, 5)
    v = [(1-u**3)/(4*u)+s, (1-u**3)/(4*u)-s, -(u**3+3)/(4*u)+s,
         (u**6-6*u**3-3)/(4*(u**4-u))-s, (u**9-u**6+15*u**3+1)/(4*(u**7-u))+s]
    v.append(-sum(v))
    coefficients = [1]
    for root in v:
        following = [0]*(1+len(coefficients))
        for i, coefficient in enumerate(coefficients):
            following[i] -= root*coefficient
            following[i+1] += coefficient
        coefficients = following
    a0, a1, a2, a3, a4, a5, a6 = coefficients
    assert a3 == -1 and a5 == 0 and a6 == 1
    h2, h1, h0 = a4*a4/3-a2, -a1, (a4/3)**3-a0
    a, b = h1-h2*h2/3, h0-h2*h1/3+2*h2**3/27
    f = 16*(-4*a**3-27*b*b)
    xs, ys = [], []
    for i, root in enumerate(v):
        z, w = root+h2/3, root*root+a4/3
        assert w**3 == z**3+a*z+b
        k, lam = w-z, 6*b/a
        h = (6*k*z+3*k*k+lam*k)/(k*k)
        x = 2*a*(h-1)
        y = 2*a*((h*h+3)*k-lam*h)
        assert y*y == x**3+f
        xs.append(x)
        ys.append(y if i % 2 == 0 else -y)
    return f, xs, ys


def residue(x, q):
    return x.numerator*pow(x.denominator, -1, q) % q


def cubic_log(a, q, zeta):
    assert a % q and pow(zeta, 3, q) == 1 and zeta != 1
    value = pow(a, (q-1)//3, q)
    return [1, zeta, zeta*zeta % q].index(value)


def det_mod_3(rows):
    a = [r.copy() for r in rows]
    determinant = 1
    for j in range(len(a)):
        pivot = next(i for i in range(j, len(a)) if a[i][j] % 3)
        if pivot != j:
            a[pivot], a[j] = a[j], a[pivot]
            determinant *= -1
        determinant *= a[j][j]
        for i in range(j+1, len(a)):
            factor = a[i][j]*pow(a[j][j], -1, 3)
            a[i] = [(v-factor*w) % 3 for v, w in zip(a[i], a[j])]
    return determinant % 3


def odd_part(n):
    while n % 2 == 0:
        n //= 2
    return n


def integer_cube(n):
    lo, hi = 0, 1 << ((n.bit_length()+2)//3)
    while lo <= hi:
        mid = (lo+hi)//2
        if mid**3 == n:
            return True
        if mid**3 < n:
            lo = mid+1
        else:
            hi = mid-1
    return False


def verify():
    four = [(97,2,26,35), (103,1,5,56), (109,4,49,63), (127,9,28,107)]
    ratio_rows = []
    for q, s, y, zeta in four:
        f, _, ys = specialize(Fraction(s))
        assert y*y % q == residue(f,q)
        alpha = [(y-residue(x,q)) % q for x in ys[:5]]
        ratio_rows.append([cubic_log(v*pow(alpha[4],-1,q) % q,q,zeta) for v in alpha[:4]])
    assert ratio_rows == [[0,1,1,2],[1,1,1,2],[0,2,2,0],[1,2,0,0]]
    assert det_mod_3(ratio_rows) == 2

    f, xs, ys = specialize(Fraction(10,1331))
    assert f < 0 and abs(f.numerator) % 2 and f.denominator//odd_part(f.denominator) == 2**9
    for x in xs[:5]:
        cube = x**3
        a = odd_part(gcd(abs(f.numerator),abs(cube.numerator)))
        b = odd_part(lcm(f.denominator,cube.denominator))
        assert integer_cube(a) and integer_cube(b)
    rows = []
    for q, y, zeta in [(13,2,3),(37,8,26),(43,19,36),(67,15,37),(103,4,56)]:
        assert y*y % q == residue(f,q)
        rows.append([cubic_log((y-residue(v,q)) % q,q,zeta) for v in ys[:5]])
    assert rows == [[0,2,1,2,1],[1,0,1,0,0],[1,2,2,1,0],[1,1,2,0,0],[2,0,2,0,1]]
    assert det_mod_3(rows) == 2
    print("Exact rational specialized maps, five odd gcd cubes, dyadic valuation -9, "
          "nine prime rows and both determinants passed.")


if __name__ == "__main__":
    verify()
