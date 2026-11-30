"""Two finite searches for a third rational five-class on hyperelliptic covers.

Requires Python 3 and PARI/GP. Set GP to the executable path when it is outside PATH.
"""

import os
import subprocess
from array import array
from fractions import Fraction
from itertools import combinations
from math import gcd, isqrt
from pathlib import Path
from struct import Struct
from tempfile import TemporaryDirectory


COEFFICIENTS = (640, 3641, 8878, 11729, 8392, 2576)


def prime(n):
    return n >= 2 and all(n % i for i in range(2, isqrt(n)+1))


def local_masks(q):
    """Use point counts over F_q and F_(q^2) to test the Jacobian and its twist."""
    chi = [0 if t == 0 else 1 if pow(t, (q-1)//2, q) == 1 else -1 for t in range(q)]
    nonsquare = chi.index(-1)
    values = [sum(c*u**(5-i) for i,c in enumerate(COEFFICIENTS)) % q for u in range(q)]
    first = [chi[640 % q] + sum(chi[values[u]]*chi[(u-r) % q] for u in range(q))
             for r in range(q)]
    second = [1]*q
    for v in range((q+1)//2):
        weights = []
        for u in range(q):
            x = y = 0
            for coefficient in COEFFICIENTS:
                x,y = (u*x+nonsquare*v*y+coefficient) % q, (v*x+u*y) % q
            weights.append(chi[(x*x-nonsquare*y*y) % q])
        kernel = [chi[(t*t-nonsquare*v*v) % q] for t in range(q)]*2
        copies = 1 if v == 0 else 2
        for r in range(q):
            second[r] += copies*sum(w*s for w,s in zip(weights, kernel[q-r:2*q-r]))
    mask = []
    for r in range(q):
        if values[r] == 0:
            mask.append(3)
            continue
        a,b = first[r],second[r]
        assert (a*a+b) % 2 == 0
        center = q*q+1+(a*a+b)//2
        mask.append(int((center+(q+1)*a) % 5 == 0) + 2*int((center-(q+1)*a) % 5 == 0))
    return mask


def surviving_parameters(rows, height):
    """Intersect the congruence masks as bitsets, then require coprime coordinates."""
    width = 2*height+1
    full = (1 << width)-1
    tables = {}
    for q, row in rows.items():
        repeats = ((1 << (q*((width+q-1)//q)))-1)//((1 << q)-1)
        allowed = [r for r,state in enumerate(row) if state]
        table = [full]
        for b in range(1,q):
            offsets = sum(1 << ((height+b*r) % q) for r in allowed)
            table.append((offsets*repeats) & full)
        tables[q] = table
    survivors = []
    for b in range(1,height+1):
        bits = full
        for q,table in tables.items():
            bits &= table[b % q]
            if not bits:
                break
        while bits:
            bit = bits & -bits
            a = bit.bit_length()-1-height
            if gcd(a,b) == 1:
                survivors.append((a,b))
            bits ^= bit
    return survivors


def rational_count(height):
    phi = list(range(height+1))
    for p in range(2,height+1):
        if phi[p] == p:
            for multiple in range(p,height+1,p):
                phi[multiple] -= phi[multiple]//p
    return 4*sum(phi[1:])-1


def pari(script):
    process = subprocess.run([os.environ.get("GP", "gp"), "-qf"], input=script+"\nquit\n",
                             text=True, capture_output=True, check=True)
    if "***" in process.stderr or "***" in process.stdout:
        raise ValueError(process.stderr+process.stdout)
    return process.stdout.splitlines()


def check_quadratic_covers(height):
    rows = {q:local_masks(q) for q in range(7,174) if prime(q) and q != 19}
    commands = ["f=640*x^5+3641*x^4+8878*x^3+11729*x^2+8392*x+2576;"]
    for q in rows:
        commands.append(f"print(vector({q},j,if(subst(f,x,j-1)%{q}==0,3,"
                        f"my(P=hyperellcharpoly(Mod(1,{q})*(x-j+1)*f));"
                        f"(subst(P,x,1)%5==0)+2*(subst(P,x,-1)%5==0))));")
    results = pari("\n".join(commands))
    assert len(results) == len(rows)
    for row, line in zip(rows.values(),results):
        assert row == [int(t) for t in line.strip("[]").split(",")]
    direct = [(a,b) for b in range(1,66) for a in range(-65,66) if gcd(a,b) == 1 and
              all(b % q == 0 or state[a*pow(b,-1,q) % q] for q,state in rows.items())]
    assert surviving_parameters(rows,65) == direct
    survivors = surviving_parameters(rows,height)
    print(f"linear covers: {rational_count(height)} rational parameters, {len(rows)} primes, "
          f"survivors {survivors}")
    assert survivors == [(-7,5)]
    result = pari("a=128;b=549;c=1007;d=936;e=368;\n"
                  "I4=12*a*e-3*b*d+c^2;J4=72*a*c*e+9*b*c*d-27*a*d^2-27*b^2*e-2*c^3;\n"
                  "print(polisirreducible(elldivpol(ellinit([-27*I4,-27*J4]),5)));")
    assert result == ["1"]


def normalized_a(i,j,h):
    numerator = -(2*i*i+2*i*j+j*j)*(4*i**4+12*i**3*j+6*i*i*j*j-2*i*j**3-j**4)
    return Fraction(numerator,4*i*i*(i+j)**2*h*h)


def check_three_quotients(height, folder):
    """Group rational ten-torsion curves by the fourth-power class of their B coefficient."""
    assert 1 <= height <= 3500
    bound = 5*height*height
    fourth_scale = array("B",[1])*(bound+1)
    for h in range(2,isqrt(isqrt(bound))+1):
        e = h**4
        fourth_scale[e::e] = array("B",[h])*(bound//e)
    record = Struct("<qhhH")
    files = [folder/f"part-{i}" for i in range(64)]
    handles = [path.open("wb") for path in files]
    params = 0
    try:
        for j in range(1,height+1):
            for i in range(-height,height+1):
                if i == 0 or i+j == 0 or 2*i+j == 0 or gcd(i,j) != 1:
                    continue
                n = i*i+3*i*j+j*j
                h = fourth_scale[abs(i)]*fourth_scale[abs(i+j)]*fourth_scale[abs(n)]
                key = i*(i+j)*n//h**4
                handles[key % len(files)].write(record.pack(key,i,j,h))
                params += 1
    finally:
        for handle in handles:
            handle.close()
    del fourth_scale
    candidates = folder/"pairs.txt"
    kernels = pairs = 0
    with candidates.open("w") as output:
        for path in files:
            first, multiples = {}, {}
            for key,i,j,h in record.iter_unpack(path.read_bytes()):
                item = (i,j,h)
                if key in first:
                    multiples.setdefault(key,[first[key]]).append(item)
                else:
                    first[key] = item
            kernels += len(first)
            for key,items in multiples.items():
                for a,b in combinations(set(normalized_a(*item) for item in items),2):
                    A,B = a*b-4*key, key*(a-b)**2
                    if B and A*A != 4*B:
                        print(f"[{A},{B}]",file=output)
                        pairs += 1
    name = candidates.as_posix().replace('"', '\\"')
    results = pari(f'v=readvec("{name}");\n'
                   'test(v)={my(found=0);for(i=1,#v,my(A=v[i][1],B=v[i][2]);'
                   'if(#nfroots(,elldivpol(ellinit([0,A,0,B,0]),5)),found++));print(found)};\n'
                   'test(v);')
    assert results == ["0"]
    print(f"three elliptic quotients: {params} parameters, {kernels} fourth-power classes, "
          f"{pairs} distinct pairs, no fifth-division rational root")


if __name__ == "__main__":
    check_quadratic_covers(100000)
    with TemporaryDirectory() as temporary:
        check_three_quotients(3500,Path(temporary))
