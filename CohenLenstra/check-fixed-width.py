"""Local and global checks for the fixed-width count. No external packages."""
from collections import Counter
from functools import lru_cache
from hashlib import sha256
from itertools import product
from math import gcd, isqrt, prod
from pathlib import Path
import json
import runpy

root = Path(__file__).resolve().parent
src = root/"check-rank-lift.py"
assert sha256(src.read_bytes()).hexdigest() == "340a0c5c5275019c21a044f3743a9a249883ac3b8d16b8aea9fd158c8a4495ae"
lift = runpy.run_path(str(src))
one, I, dot, exact = (lift[k] for k in ("one", "I", "dot", "exact"))
cyclic = one["cyclic"]


@lru_cache(maxsize=150000)
def factors(n):
    assert n > 0
    powers = []
    p = 2
    while p*p <= n:
        e = 0
        while n % p == 0:
            n //= p
            e += 1
        if e:
            powers.append((p,e))
        p = p+1 if p == 2 else p+2
    if n > 1:
        powers.append((n,1))
    return tuple(powers)


def vp(n,p):
    assert n
    e = 0
    while n%p == 0:
        e += 1
        n //= p
    return e


def ordinary_ideal(r,Y,q):
    return all(p <= r or e == 1 for p,e in factors(Y*abs(q)))


def generate(d,R,include_equal=False):
    lines = I["planes"]["order_three_lines"](d,None)
    classes = [(a,t*b) for a,b in lines for t in (-1,1)]
    cut = max(6,R)
    choices = {f:[row for row in one["theta_row"](d,f,R)
                  if ordinary_ideal(cut,row[0],row[1][1])] for f in classes}
    for f,h in product(classes,repeat=2):
        if f == I["inverse"](h) or (f == h and not include_equal):
            continue
        j = I["inverse"](I["compose"](d,f,h))
        missing = I["compose"](d,h,I["inverse"](j))[0]
        for triple in product(choices[f],choices[h],choices[j]):
            Y,alpha,(u,v) = one["generators"](d,triple)
            q = tuple(z for w,z in alpha)
            M = abs(prod(q)-v**3)
            if not v or not M:
                continue
            n = tuple(exact(v*w-u*z,2*y) for y,(w,z) in zip(Y,alpha))
            if not all(n):
                continue
            if any(p<=cut for p,e in factors(gcd(v,M)*gcd(*n))):
                continue
            yield Y,alpha,u,v,q,n,M,missing

def determinant(rows):
    a,b,c = rows
    return dot(a,one["cross"](b,c))


def local_rows(p,e,Q,n,Y):
    """Choose the local lattice from a witness. Return its basis and type."""
    v,a,b,c = Q
    q = a,b,c
    m = a*b*c-v**3
    assert vp(m,p) == e
    if not v%p:
        assert p > 6 and e == 1 and sum(t%p == 0 for t in q) == 1
        i,j,k = next(t for t in cyclic if q[t[0]]%p == 0)
        assert n[i]%p == 0 and n[j]*n[k]%p
        l = n[k]*pow(n[j],-1,p)%p
        assert (q[j]*l**3-q[k])%p == 0
        r,s,t = [0]*3,[0]*3,[0]*3
        r[j],r[k],s[i],t[k] = 1,l,p,p
        return (tuple(r),tuple(s),tuple(t)),"leading"
    assert prod(q)%p
    content = vp(gcd(*n),p)
    axis = int(content > 0 and prod(Y)%p == 0)
    if axis:
        assert p > 6 and all(vp(y,p) == 1 for y in Y)
        assert content >= 2 and e >= 3
    b0 = p**(2*axis)
    r = tuple(exact(z,b0) for z in n)
    norms = tuple(exact(y,p**axis) for y in Y)
    e0 = e-3*axis
    s = content-2*axis
    assert e0 >= 2*s
    for i,j,k in cyclic:
        assert q[i]*r[j]*r[k]-v*r[i]**2 == (m//p**(3*axis))*norms[i]
    g = p**s
    H = p**(e0-2*s)
    x,y,z = (t//g for t in r)
    assert gcd(x*y*z,H) == 1
    l,k = y*pow(x,-1,H)%H, z*pow(x,-1,H)%H
    assert (a*l**3-b)%H == (a*l*k-v)%H == 0
    A = B = 0
    if s:
        assert prod(norms)%p and p > 6
        w = norms[0]*c*pow(v*norms[2],-1,g)%g
        G = p**e0
        L = lift["lift"](b,a,w,g,G)
        K = a*pow(v*L,-1,G)%G
        assert dot(r,(1,L,K))%G == 0
        W = exact(1+L*l+K*k,H)
        A = -W*pow(L,-1,g)%g
        B = -K*pow(L,-1,g)%g
    rows = (g,g*(l+H*A),g*k),(0,p**e0,0),(0,g*H*B,g*H)
    kind = ("axis" if axis else "ordinary")+("_lift" if s else "")
    return tuple(tuple(u*b0 for u in v0) for v0 in rows),kind


def coords(rows,n):
    return tuple(exact(dot(n,one["cross"](rows[j],rows[k])),determinant(rows))
                 for i,j,k in cyclic)


def verify(d,R,witness,stats,examples):
    Y,alpha,u,v,q,n,M,missing = witness
    m = prod(q)-v**3
    P = prod(Y)
    for i,j,k in cyclic:
        assert 2*(q[j]*n[k]**3-q[k]*n[j]**3) == m*(q[k]*alpha[j][0]-q[j]*alpha[k][0])
    t = gcd(v,*q)
    Q0 = tuple(exact(a,t) for a in (v,*q))
    n0 = tuple(exact(a,t) for a in n)
    M0 = exact(M,t**3)
    assert all(p>6 and e==1 and prod(Q0[1:])%p for p,e in factors(t))
    assert lift["window"]["unit"]["coordinates"](Q0,n0) == (Y,u,-t*t*d)
    assert all(M0%p == 0 for p,_ in factors(gcd(*n0)))
    tr = [exact(u*alpha[i][0]+d*v*q[i],2*Y[i]) for i in range(3)]
    def length(z):
        return sum(Y[j]*Y[k]*z[i]**2+tr[i]*z[j]*z[k] for i,j,k in cyclic)
    assert length(n0) == 0
    kinds = set()
    if t > 1:
        kinds.add("common")
        if gcd(t,M0)>1:
            kinds.add("common_overlap")
    for p,e in factors(M0):
        rows,kind = local_rows(p,e,Q0,n0,Y)
        power = p**(2*e)
        assert abs(determinant(rows)) == power
        c0 = coords(rows,n0)
        assert gcd(*c0)%p
        assert all(length(r)%power == 0 for r in rows)
        for i,j,k in cyclic:
            z = tuple(a+b for a,b in zip(rows[j],rows[k]))
            assert length(z)%power == 0
        stats["local_bases"] += 1
        stats[kind] += 1
        if kind != "ordinary":
            kinds.add(kind)
    keep = (R**2*missing**2 >= d and M**4*2**480 >= R**18*d**3
            and dot(n,n)*2**240 >= R**4*d)
    if keep:
        stats["retained"] += 1
    for k in sorted(kinds):
        stats["with_"+k] += 1
        if keep:
            stats["retained_"+k] += 1
        if k not in examples or keep and not examples[k]["kept"]:
            examples[k] = dict(Y=Y,Q=(v,*q),n=n,t=t,M=M,M0=M0,least_missing=missing,kept=keep)
    return keep


def check_field(d,R):
    stats = Counter()
    examples = {}
    for w in generate(d,R):
        stats["triples"] += 1
        verify(d,R,w,stats,examples)
    # Each retained triple has four compatible sign choices, then
    # division by two identifies the two opposite vector signs.
    n = 2*stats["retained"]
    T = 1+2*len(I["planes"]["order_three_lines"](d,None))
    assert n <= 1024*R**3*(T-1)*(T-3)
    return dict(D=-d,R=R,T=T,count=n,score=lift["window"]["score"](n,R),
                actual=max(T-3,0),tests=stats,examples=examples)

def HNF(rows):
    # Row operations to make the basis triangular with small off-diagonal entries.
    rows = list(rows)
    for i in range(3):
        for j in range(i+1,3):
            while rows[j][i]:
                q = rows[i][i]//rows[j][i]
                rows[i],rows[j] = rows[j],tuple(a-q*b for a,b in zip(rows[i],rows[j]))
        if rows[i][i] < 0:
            rows[i] = tuple(-a for a in rows[i])
        for j in range(i):
            q = rows[j][i]//rows[i][i]
            rows[j] = tuple(a-q*b for a,b in zip(rows[j],rows[i]))
    return rows


def intersect(B, normal, m):
    B = list(B)
    for i in (1,2):
        while (y := dot(B[i],normal)):
            q = dot(B[0],normal)//y
            B[0],B[i] = B[i],tuple(a-q*b for a,b in zip(B[0],B[i]))
    k = m//gcd(m,dot(B[0],normal))
    B[0] = tuple(j*k for j in B[0])
    return HNF(B)


def sextic(Q,n):
    v,a,b,c = Q
    x,y,z = n
    m = a*b*c-v**3
    return ((b*c*x**3+a*c*y**3+a*b*z**3-3*v*v*x*y*z)**2
            -4*m*(c*(x*y)**3+b*(x*z)**3+a*(y*z)**3-3*v*(x*y*z)**2))


def global_example(d,ex):
    Y,Q,n,t,M0 = (ex[k] for k in ("Y","Q","n","t","M0"))
    q = tuple(a//t for a in Q)
    r = tuple(a//t for a in n)
    B = [(1,0,0),(0,1,0),(0,0,1)]
    for p,e in factors(M0):
        rows,kind = local_rows(p,e,q,r,Y)
        for i,j,k in cyclic:
            B = intersect(B,one["cross"](rows[j],rows[k]),p**(2*e))
    assert determinant(B) == M0**2
    assert gcd(*coords(B,r)) == 1
    assert sextic(q,r) == -d*t*t*M0**4
    signed = lift["window"]["unit"]["coordinates"](Q,n)
    assert signed[0] == Y and signed[2] == -d
    u = signed[1]
    v = Q[0]
    tr = [exact(2*Q[i+1]*prod(Y)+u*n[i]*Y[i],v*Y[i]) for i in range(3)]
    def norm(z):
        return sum(Y[j]*Y[k]*z[i]**2+tr[i]*z[j]*z[k] for i,j,k in cyclic)
    assert norm(r) == 0
    checks = 0
    for x in product(range(-3,4),repeat=3):
        z = tuple(sum(x[i]*B[i][j] for i in range(3)) for j in range(3))
        a = exact(norm(z),M0**2)
        if any(one["cross"](r,z)):
            assert a >= ex["least_missing"]
        else:
            assert not a
        checks += 1
    return dict(basis=B,coordinates=coords(B,r),checks=checks)


def planes(Q,p):
    assert prod(Q[1:])*(prod(Q[1:])-Q[0]**3)%p
    # Every two-dimensional linear subspace is the kernel of a unique
    # projective normal vector. Test its p+1 projective points directly.
    normals = [(1,i,j) for i,j in product(range(p),repeat=2)]
    normals += [(0,1,i) for i in range(p)]+[(0,0,1)]
    zeros = [n for n in normals if sextic(Q,n)%p == 0]
    hits = [sum(dot(z,v)%p == 0 for z in zeros) for v in normals]
    assert max(hits) <= 6 and len(hits) == 1+p+p*p
    return dict(Q=Q,p=p,planes=len(hits),zeros=len(zeros),max_on_line=max(hits))


def residues():
    cases = 0
    for R in (2,3,4,5,6,9,16,32,100,1024):
        L = R**11
        J = 2
        while 3**J < R**4:
            J += 1
        def weight(N):
            return sum(2*3**j for j in range(1,J)
                       if 24*N > 2*R**3*(3**j-1)*(3**j-3))
        assert weight(L-1) == weight(L) == 3**J-3
        assert weight(L%L) == 0
        cases_to_check = {0,1,2,L-1,L,L+1}
        for j in range(1,J):
            cutoff = 2*R**3*(3**j-1)*(3**j-3)//24
            assert weight(cutoff) == 3**j-3
            assert weight(cutoff+1) == 3**(j+1)-3
            cases_to_check.update((cutoff,cutoff+1))
        for k,t in product(cases_to_check,(0,1,2,7,10**6)):
            N = k+t*L
            assert 0 <= L*(weight(N)-weight(N%L)) <= 3*R**4*N
            assert int(N > 0)-int(N%L > 0) in (0,1)
            cases += 1
    return dict(cases=cases, example=dict(R=2,L=2048,count=2048,score=24,residue_score=0))


def report():
    rows = [check_field(d,R) for d,R in [(19427,3),(3321607,3),(3321607,4),(3321607,6)]]
    examples = {}
    for row in rows:
        assert row["count"]%24 == 0
        for key,ex in row["examples"].items():
            if key not in examples or ex["kept"] and not examples[key]["kept"]:
                examples[key] = dict(ex,D=row["D"],R=row["R"],global_check=global_example(-row["D"],ex))
        del row["examples"]
    assert all(s in examples for s in ("common","leading","ordinary_lift","axis","common_overlap"))
    all_tests = sum((x["tests"] for x in rows),Counter())
    curves = []
    for p in (7,11,13,17,19):
        for v in (0,1,2):
            for a,b,c in ((1,1,1),(3,2,4),(2,3,5)):
                if (a*b*c-v**3)%p:
                    curves.append(planes((v,a,b,c),p))
    return dict(sample=rows,tests=all_tests,examples=examples,residues=residues(),curves=curves,
                planes=sum(x["planes"] for x in curves))


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    print(json.dumps(report(),sort_keys=True,indent=2))