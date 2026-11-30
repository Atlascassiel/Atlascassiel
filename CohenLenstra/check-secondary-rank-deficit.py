"""Rational enclosures for the variation forced by the known mean 3-torsion deficit."""

from fractions import Fraction as F
from math import ceil, floor, isqrt, prod

from rankquotients import surjections


def constant_interval(p, terms=60):
    q = F(1, p)
    upper = prod(1 - q**j for j in range(1, terms + 1))
    return upper * (1 - q**terms / (p - 1)), upper


def decimal_interval(bounds, places=10):
    scale = 10**places
    low = floor(bounds[0] * scale)
    high = ceil(bounds[1] * scale)
    return f"[{low//scale}.{low%scale:0{places}d}, {high//scale}.{high%scale:0{places}d}]"


def square_partitions(n, maximum):
    if n == 0:
        yield ()
        return
    for h in range(min(maximum,isqrt(n)),0,-1):
        for tail in square_partitions(n-h*h,h):
            yield (h,)+tail


def individual_bound(deficit, constants, cutoff=32):
    """The largest model atoms, in decreasing order, whose deficits must absorb the bias."""
    groups=[]
    for volume in range(1,cutoff+1):
        for cols in square_partitions(volume,isqrt(volume)):
            rows=tuple(sum(h>=i for h in cols) for i in range(1,cols[0]+1))
            aut=surjections(3,rows,rows)
            formula=F(3**volume)
            for length in set(rows):
                formula*=prod(1-F(1,3**j) for j in range(1,rows.count(length)+1))
            assert formula==aut and aut>=2**volume
            groups.append((aut,rows))
    groups.sort()
    def compute(c):
        total=0
        marked=F(0)
        for i,(aut,rows) in enumerate(groups):
            reward=3**len(rows)-1
            total+=reward
            marked+=F(reward,aut)
            point=(deficit-1+c*marked)/total
            next_mass=c/groups[i+1][0] if i+1<len(groups) else 0
            if point>=next_mass:
                assert c/aut>=point>F(1,2**(cutoff+1))
                return point,i+1
        raise AssertionError("cutoff too small")
    lower,k=compute(constants[0])
    upper,k2=compute(constants[1])
    assert k==k2
    return (lower,upper),[s for _,s in groups[:k]]


def rank_certificate(label, counts, cyclic_three):
    p = 3
    sample = sum(counts)
    probabilities = [F(count, sample) for count in counts]
    target_mean = 2
    empirical_mean = sum(mass * p**r for r, mass in enumerate(probabilities))
    deficit = target_mean - empirical_mean
    assert 0 < deficit < 1
    constants = constant_interval(p)
    weights = [F(1)]
    for r in range(1, max(len(counts), 12)):
        weights.append(weights[-1] * F(p, (p**r-1)**2))
    def reward_tail(r, c):
        return 1 - c * sum((p**j-1)*weights[j] for j in range(r + 1))
    chosen = next(r for r in range(1, len(weights))
                  if max(reward_tail(r,c) for c in constants) <= deficit)
    assert min(reward_tail(chosen-1, c) for c in constants) >= deficit
    def certificate(c):
        upper_ranks = 1 - c*sum(weights[:chosen+1])
        partial = (deficit-reward_tail(chosen,c))/(p**chosen-1)
        assert 0 <= partial <= c*weights[chosen]
        return upper_ranks + partial
    forced = sorted(certificate(c) for c in constants)
    actual = sorted(sum(max(0, mass - c*weights[r])
                        for r, mass in enumerate(probabilities)) for c in constants)
    threshold = sorted(max(sum(probabilities[:j])-c*sum(weights[:j])
                           for j in range(1,chosen+1)) for c in constants)
    residual = F(0)
    weighted = F(0)
    for r in range(1,len(counts)+1):
        previous = probabilities[r-1]
        current = probabilities[r] if r < len(counts) else 0
        balance = (p**r-1)**2 * current - p * previous
        residual += abs(balance) / (p**r-1)**2
        weighted += balance / p**r
    assert weighted == -deficit
    assert forced[1] <= threshold[0] and threshold[1] <= actual[1]
    assert F(2,7)*residual <= actual[0] <= actual[1] <= F(64,61)*residual
    individual, candidates = individual_bound(deficit,constants)
    cyclic_gap = [c/2 - F(cyclic_three,sample) for c in constants]
    assert min(cyclic_gap)>0
    print(f"{label}: fields={sample} ranks={counts}")
    print(f"  mean={empirical_mean} deficit={deficit} tail cutoff={chosen}")
    print("  optimal lower bound from mean alone =", decimal_interval(forced))
    print("  observed threshold discrepancy =", decimal_interval(threshold))
    print("  observed rank total variation =", decimal_interval(actual))
    print("  adjacent-rank residual sum =",decimal_interval([residual,residual]))
    print("  optimal compulsory individual deficit =",decimal_interval(individual),
          "candidate groups =",candidates)
    print("  observed C3 deficit =",decimal_interval(cyclic_gap))


def check_rectangles():
    for p in (3,5,7,11):
        q=F(1,p)
        eta = [F(1)]
        for j in range(1,20):
            eta.append(eta[-1]*(1-q**j))
        def rect(m,r):
            return q**(r*(r+m))/(eta[r]*eta[r+m])
        for m in range(8):
            for n in range(9):
                left=sum(rect(m,r) for r in range(n+1))
                right=sum(rect(m+1,r) for r in range(n+1))
                assert right-left == q**(n+m+1)*rect(m+1,n)
                assert (p**(n+1)-1)*rect(0,n+1) == rect(1,n)
    print("288 finite Durfee rectangle identities verified over the rationals")


if __name__ == "__main__":
    check_rectangles()
    rank_certificate("PARI, X=30000",[5835,3243,47],2259)
    # Mosunov's summary Table 6.24, cross-checked with Mosunov–Jacobson Table 9.
    rank_certificate("Mosunov and Jacobson, X=2^40",
                     [188414187788,139513153577,6260628955,23481723,6627],93015537573)
