"""Exact checks for RankTail.md. Requires the adjacent RankWindowCheck.json."""
from functools import lru_cache
from hashlib import sha256
from itertools import product
import json
from pathlib import Path


def cost(R, j):
    a = 3**j
    return 2*R**3*(a-1)*(a-3) + 1


def tail(R, J, N):
    total = 0
    while cost(R, J) <= N:
        total += 2*3**J
        J += 1
    return total


def budget(R, J, m, S):
    """Exact maximum discarded score over m bins >= C_(J-1) of sum S."""
    floor = cost(R, J-1)
    assert R >= 1 and J >= 2 and m > 0 and S >= m*floor
    unit = 2*3**J
    price = cost(R, J)-floor
    available = S-m*floor
    # Store the remaining budget in roots. Higher prices need not be
    # multiples of the first price.
    @lru_cache(None)
    def best(count, free):
        if not count or free < price:
            return 0, ()
        if free <= count*price:
            n = free//price
            return n*unit, (cost(R, J),)*n
        ans = (0, ())
        j = J
        while (extra := cost(R, j)-floor) <= free:
            value, bins = best(count-1, free-extra)
            ans = max(ans, (value+3**(j+1)-3**J, (cost(R, j),)+bins))
            j += 1
        return ans
    score, bins = best(m, available)
    allocation = list(bins)+(m-len(bins))*[floor]
    allocation[0] += S-sum(allocation)
    assert sum(allocation) == S and min(allocation) >= floor
    assert sum(tail(R, J, n) for n in allocation) == score
    assert score <= unit*(available//price)
    return score, sorted(allocation, reverse=True)


def thresholds():
    checks = equalities = high = 0
    for R, J in product((1, 2, 3, 11, 100, 10**6), range(2, 31)):
        a, b = cost(R, J-1), cost(R, J)
        assert b-a == 16*R**3*3**(J-1)*(3**(J-1)-1)
        assert 27*b >= 32*R**3*9**J
        for k, e in product(range(J-1, J+12), (-1, 0, 1)):
            N = cost(R, k)+e
            t = tail(R, J, N)
            assert t == (3**(k+1 if e >= 0 else k)-3**J if N >= b else 0)
            assert 16*R**3*3**J*t <= 27*N
            for c in (0, a, b-1):
                left = (b-c)*t
                right = 2*3**J*max(N-c, 0)
                assert left <= right
                if N == b:
                    assert left == right
                    equalities += 1
                checks += 1
    for T in list(range(9, 150))+[3**k for k in range(2, 41)]+[100000, 100001, 100002]:
        pairs = (T-1)*(T-3)
        for K, U in product(((T-1)//100000, (T-1)//100000+1), (9, T)):
            z4 = pairs if 100000*K <= T-1 else 0
            assert 16*U*T <= 27*z4+1800000*U*K
            high += 1
    return dict(prices=checks, equality=equalities, large_fields=high)


def exhaust():
    cases = 0
    for R, J, m in product((1, 2), range(2, 5), range(1, 5)):
        floor = cost(R, J-1)
        choices = [(cost(R, k)-floor, 3**(k+1)-3**J) for k in range(J-1, J+4)]
        options = [(sum(x for x,_ in row), sum(y for _,y in row))
                   for row in product(choices, repeat=m)]
        for used in sorted({a for a,_ in options}):
            for limit in (used-1, used, used+1):
                if limit < 0:
                    continue
                assert limit < cost(R, J+4)-floor
                expected = max(y for x,y in options if x <= limit)
                assert budget(R, J, m, m*floor+limit)[0] == expected
                cases += 1
    return cases


def sample():
    p = Path(__file__).resolve().parent/'RankWindowCheck.json'
    assert sha256(p.read_bytes()).hexdigest() == "2dcb0027d462d01bf303a57334af39a76fe520089d9c0995053f98f7f5d6156d"
    report = json.loads(p.read_text())["search"]
    summary = report["totals"]
    windows = report["windows"]
    assert sum(w["totals"]["roots"] for w in windows) == summary["roots"]
    assert {s for w in windows for _,s,_ in w["groups"]} == {0, 6}
    m = sum(n for w in windows for _,s,n in w["groups"] if s)
    S = summary["roots"]
    assert (m,S) == (43,3696)
    R = 2
    J = 2
    low = [S//m+(i < S % m) for i in range(m)]
    assert sum(low) == S and min(low) > 0 and max(low) < cost(R, J)
    lower = 6*m
    more, allocation = budget(R, J, m, S)
    assert summary["read"] == lower == 258 and more == 72
    assert sum(tail(R, 1, n) for n in allocation) == lower+more == 330
    C2, C3 = cost(R, 2), cost(R, 3)
    greedy = [C2, C3+1-C2]
    maximum, pair = budget(R, J, 2, C3+1)
    assert pair == [9985, 1] and maximum == 72
    assert sum(tail(R, 1, n) for n in greedy) == 48
    assert sum(tail(R, 1, n) for n in pair) == 84
    return dict(fields=summary["fields"], roots=S, positive=m, true_excess=summary["true"],
                actual_score=summary["read"], minimum=lower, maximum=lower+more,
                example_maximizer=allocation, greedy=greedy, optimum=pair)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    print(json.dumps(dict(checks=thresholds(), budgets=exhaust(), sample=sample()),
                     sort_keys=True, indent=2))