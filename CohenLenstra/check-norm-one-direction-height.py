"""Find the least projective heights of all six markings in the worked cubic.

Run with Python 3 and PARI/GP on PATH, or give --gp /path/to/gp.
Every modular exclusion is necessary. PARI decides the surviving cube equations.
"""

import argparse
import json
from math import gcd
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory


def split_tests(count):
    tests = {}
    for q in range(7, 2000, 6):
        if any(q % n == 0 for n in range(2, int(q**0.5) + 1)):
            continue
        roots = [r for r in range(q) if (r**3 - r*r + 19*r + 66) % q == 0]
        if any((3*r*r - 2*r + 19) % q == 0 for r in roots):
            continue
        s = next(s for s in range(q) if (s*s+3) % q == 0)
        local = []
        for r in roots:
            n = 2-r
            if (n*n+27) % q == 0:
                continue
            # The known character has torus coordinate (2-r)/3 at this place.
            z = pow((n+3*s)*pow(n-3*s, -1, q) % q, (q-1)//3, q)
            if z != 1:
                local.append((r, z))
        if local:
            tests[q] = (s, local)
        if sum(len(locals_[1]) for locals_ in tests.values()) >= count:
            break
    return tests


def compatible(a, b, c, q, s, roots, sign):
    trace = 3*a+b-37*c
    e2 = 3*a*a+2*a*(b-37*c)+19*b*b+217*b*c+493*c*c
    for r, known in roots:
        n = (e2-2*trace*(a+b*r+c*r*r)) % q
        d = e2 % q
        # At a zero or pole this reduction gives no exclusion.
        if (n*n+3*d*d) % q == 0:
            continue
        z = pow((n+s*d)*pow(n-s*d, -1, q) % q, (q-1)//3, q)
        expected = known if sign == 1 else pow(known, -1, q)
        if z != expected:
            return False
    return True


def residue_rows(q, data, sign, height):
    s, roots = data
    height_mask = (1 << (height+1))-1
    repeats = ((1 << (q*((height+q)//q)))-1) // ((1 << q)-1)

    def repeated(bits):
        return (bits*repeats) & height_mask

    # Projective invariance reduces the expensive character checks to q^2+q+1.
    regular = [[a for a in range(q) if compatible(a, 1, c, q, s, roots, sign)]
               for c in range(q)]
    infinite = [a for a in range(q) if compatible(a, 0, 1, q, s, roots, sign)]
    rows = []
    for b in range(q):
        row = []
        for c in range(q):
            if b:
                possible = regular[c*pow(b, -1, q) % q]
                bits = sum(1 << (b*a % q) for a in possible)
            elif c:
                bits = sum(1 << (c*a % q) for a in infinite)
            else:
                bits = (1 << q)-1 if compatible(1, 0, 0, q, s, roots, sign) else 1
            row.append(repeated(bits))
        rows.append(row)
    return rows


def directions(height, sign, tests):
    first = list(tests)[:7]
    rest = [(q, *tests[q]) for q in tests if q not in first]
    tables = [(q, residue_rows(q, tests[q], sign, height)) for q in first]
    allowed = (1 << (height+1))-1
    candidates = []
    for b in range(-height, height+1):
        rows = [(q, table[b % q]) for q, table in tables]
        for c in range(-height, height+1):
            bits = allowed
            for q, row in rows:
                bits &= row[c % q]
                if not bits:
                    break
            while bits:
                least = bits & -bits
                bits ^= least
                a = least.bit_length()-1
                if a == 0 and (b < 0 or (b == 0 and c <= 0)):
                    continue
                if gcd(gcd(a, b), c) != 1:
                    continue
                trace = 3*a+b-37*c
                e2 = 3*a*a+2*a*(b-37*c)+19*b*b+217*b*c+493*c*c
                if trace and e2 and all(compatible(a, b, c, q, s, roots, sign) for q, s, roots in rest):
                    candidates.append([a, b, c])
    return sorted(candidates, key=lambda direction: max(map(abs, direction)))


def cross_check_sieve(tests):
    # Compare the periodic bit masks with the same local tests applied one by one.
    height = 8
    for sign in (-1, 1):
        direct = set()
        for a in range(height+1):
            for b in range(-height, height+1):
                for c in range(-height, height+1):
                    if not any((a,b,c)) or next(u for u in (a,b,c) if u) < 0:
                        continue
                    if gcd(gcd(a,b),c) != 1:
                        continue
                    trace = 3*a+b-37*c
                    e2 = 3*a*a+2*a*(b-37*c)+19*b*b+217*b*c+493*c*c
                    if trace and e2 and all(compatible(a,b,c,q,s,roots,sign)
                                            for q,(s,roots) in tests.items()):
                        direct.add((a,b,c))
        assert direct == {tuple(d) for d in directions(height,sign,tests)}


def exact_tests(gp, minus, plus):
    source = Path(__file__).with_name("check-norm-one-nonics.gp").read_text(encoding="utf-8")
    library, separator, _ = source.partition("iferr(trivial_character();")
    assert separator
    proof = r"""
height_check(dirlist,sign) = {
  my(f=x^3-x^2+19*x+66,t=Mod(x,f),K=nfinit(f),T=varhigher("heightroot",x));
  my(z=(2-t)/3,v=cube_point((-5-2*t)/3));
  my(reps=[sign*product_point(z,-v),sign*z,sign*product_point(z,v)],out=vector(3));
  foreach([[1,0,0],[0,1,0],[0,0,1],[1,1,0],[1,0,1],[0,1,1]],d,
    my(a=d[1],b=d[2],c=d[3],h=charpoly(a+b*t+c*t^2,'y));
    if(-polcoef(h,2)!=3*a+b-37*c || polcoef(h,1)!=3*a^2+2*a*(b-37*c)+19*b^2+217*b*c+493*c^2,
      error("trace or quadratic form disagrees with the field polynomial"))
  );
  foreach(dirlist,d,
    my(a=d[1],b=d[2],c=d[3],vdir=a+b*t+c*t^2,poly=charpoly(vdir,'y));
    my(tr=-polcoef(poly,2),e2=polcoef(poly,1),coord=1-2*tr*vdir/e2);
    for(i=1,3,if(!out[i] && cube_equivalence(K,coord,reps[i],T)[2],out[i]=d));
    if(sum(i=1,3,type(out[i])=="t_VEC")==3,break)
  );
  if(sum(i=1,3,type(out[i])=="t_VEC")!=3,error("missing normalized class"));
  print("CERTIFIED ",sign," ",out)
};
"""
    with TemporaryDirectory() as directory:
        path = Path(directory)/"verify.gp"
        path.write_text(library + proof +
                        f"iferr(height_check({json.dumps(minus)},-1);"
                        f"height_check({json.dumps(plus)},1),E,print(E);quit(1));\nquit(0);\n",
                        encoding="utf-8")
        run = subprocess.run([gp, "-fq", str(path)], capture_output=True, text=True, check=True)
    results = {}
    for line in run.stdout.splitlines():
        if line.startswith("CERTIFIED "):
            _, sign, values = line.split(" ", 2)
            results[int(sign)] = json.loads(values)
    assert set(results) == {-1, 1}, run.stderr
    return results


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--gp", default="gp")
    args = parser.parse_args()
    tests = split_tests(18)
    cross_check_sieve(tests)
    # The three positive classes have witnesses of heights 45, 1 and 49.
    # Inverting (49,21,-13) supplies a negative witness of height 967.
    minus = directions(967, -1, tests)
    plus = directions(49, 1, tests)
    results = exact_tests(args.gp, minus, plus)
    print("Cross-checked the projective sieve through height 8 for both orientations.")
    print(f"After local tests: {len(minus)} directions through 967 and {len(plus)} through 49")
    for sign in (-1, 1):
        print(f"Orientation {sign}: witnesses {results[sign]}, exact minimum heights "
              f"{[max(map(abs,d)) for d in results[sign]]}")


if __name__ == "__main__":
    main()
