"""Exact least error in any adjacent-rank comparison given a deficient mean."""

from fractions import Fraction as F
from itertools import combinations_with_replacement


def ratio(p, r):
    return F(p, (p**(r+1) - 1)**2)


def mean(p, law):
    return sum(p**r * mass for r, mass in enumerate(law))


def clipped_witness(p, target):
    if not 1 <= target < 2:
        raise ValueError("the mean must be at least one and less than two")
    if target == 1:
        return ratio(p, 0), [F(1)]
    slope, offset = [F(1)], [F(0)]
    r = 0
    while True:
        a = ratio(p, r)
        slope.append(a*slope[-1])
        offset.append(1 + a*offset[-1])
        r += 1
        truncated_mean = mean(p, slope) / sum(slope)
        if truncated_mean <= target:
            continue
        cost = mean(p, offset) - truncated_mean*sum(offset)
        cap = (truncated_mean - target) / cost
        first = (1 + cap*sum(offset)) / sum(slope)
        law = [q*first-b*cap for q,b in zip(slope, offset)]
        if law[-1] <= 0 or ratio(p, r)*law[-1] > cap:
            continue
        assert all(mass > 0 for mass in law) and sum(law) == 1 and mean(p, law) == target
        assert max_adjacent(p, law) == max_adjacent(p, law, absolute=True) == cap
        return cap, law


def max_adjacent(p, law, absolute=False):
    errors = [ratio(p,r)*mass - following
              for r,(mass,following) in enumerate(zip(law,law[1:]+[F(0)]))]
    return max([F(0)] + [abs(error) if absolute else error for error in errors])


def dual_bound(p, law, r):
    """Collapse all higher ranks into r. Derive a lower bound by backward recursion."""
    weights = [F(1)]
    for j in range(r):
        weights.append(weights[-1] * ratio(p,j))
    center = mean(p,weights) / sum(weights)
    dual = [F(0)] * r
    dual[-1] = p**r - center
    for j in range(r-1, 0, -1):
        dual[j-1] = p**j - center + ratio(p,j)*dual[j]
    assert ratio(p,0)*dual[0] == center-1 and all(b > 0 for b in dual)
    clipped = (law + [F(0)] * r)[:r] + [sum(law[r:])]
    error = sum(b * (ratio(p,j)*clipped[j]-clipped[j+1]) for j,b in enumerate(dual))
    assert error == center-mean(p,clipped)
    assert error <= sum(dual)*max_adjacent(p,law)
    return (center-mean(p,law)) / sum(dual)


def check_samples():
    sources = [(30000, [5835,3243,47]),
               (2**40, [188414187788,139513153577,6260628955,23481723,6627])]
    for cutoff, counts in sources:
        law = [F(n,sum(counts)) for n in counts]
        target = mean(3,law)
        cap, witness = clipped_witness(3,target)
        r = len(witness)-1
        assert cap == dual_bound(3,law,r) == dual_bound(3,witness,r)
        observed = max_adjacent(3,law)
        assert max(ratio(3,j)*law[j]-law[j+1] for j in range(r)) >= cap
        print(f"X={cutoff}: mean={target}, ranks 0 through {r-1} compared with their successors")
        print(f"  optimal cap={cap} ({100*float(cap):.8f} percentage points)")
        print(f"  observed maximum={observed} ({100*float(observed):.8f} percentage points)")
        print(f"  attaining law={','.join(map(str,witness))}")


def verify_extrema():
    comparisons = 0
    for p in (3,5,7,11):
        for denominator in (10,30,100):
            for loss in (1,3,7,9):
                target = 2-F(loss,denominator)
                cap, law = clipped_witness(p,target)
                r = len(law)-1
                assert cap == dual_bound(p,law,r)
                assert all(dual_bound(p,law,k) <= cap for k in range(1,r+5))
                comparisons += 1
        # Independent exhaustive rational inputs, including disconnected supports.
        for ranks in combinations_with_replacement(range(4), 14):
            law = [F(ranks.count(r),14) for r in range(4)]
            target = mean(p,law)
            if target >= 2:
                continue
            cap, witness = clipped_witness(p,target)
            assert max_adjacent(p,law) >= cap
            if len(witness) > 1:
                assert dual_bound(p,law,len(witness)-1) == cap
            comparisons += 1
    print(f"{comparisons} exact extremal or independent rational-law checks passed")


if __name__ == "__main__":
    check_samples()
    verify_extrema()
