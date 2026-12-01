"""Bound a quadratic class number by counting all possible primitive least ideals."""

from bisect import bisect_right
from math import isqrt


FIELDS = (
    (140595439162833203, 135185724),
    (860811122179340923, 192602421),
    (12452452498564624787, 984922236),
    (527389215006478795627, 3369461328),
)


def primes_through(limit):
    sieve = bytearray(b"\x01") * (limit + 1)
    sieve[:2] = b"\x00\x00"
    for p in range(2, isqrt(limit) + 1):
        if sieve[p]:
            sieve[p*p::p] = bytes((limit-p*p)//p + 1)
    return [n for n in range(2, limit + 1) if sieve[n]]


def prime_weight(d, p):
    """Number of primitive ideals of norm p for fundamental discriminant -d."""
    if d % p == 0:
        return 1
    if p == 2:
        return 2 if -d % 8 in (1, 7) else 0
    return 2 if pow(-d, (p-1)//2, p) == 1 else 0


def prime_counts_on_quotients(bound, primes):
    """Exact pi(x) at all floor(bound/k), by sieving out each least prime factor."""
    root = isqrt(bound)
    values = [bound//i for i in range(1, root+1)]
    values.extend(range(bound//(root+1), 0, -1))
    counts = {x: x-1 for x in values}
    for p in primes:
        square = p*p
        if square > bound:
            break
        before = counts[p-1]
        for x in values:
            if x < square:
                break
            counts[x] -= counts[x//p] - before
    return counts


def primitive_counts_small(limit, primes, weights):
    """Direct prime-factor sieve for the individual coefficients through limit."""
    values = [1] * (limit + 1)
    values[0] = 0
    for p, w in zip(primes, weights):
        if p > limit:
            break
        for n in range(p, limit+1, p):
            values[n] *= w
        if w == 1:
            for n in range(p*p, limit+1, p*p):
                values[n] = 0
    return values


def upper_at_square_root(d, bound, primes):
    root = isqrt(bound)
    small = primes[:bisect_right(primes, root)]
    weights = [prime_weight(d, p) for p in small]
    before = [0]
    for w in weights:
        before.append(before[-1]+w)
    pi = prime_counts_on_quotients(bound, small)
    # Beyond root every prime is provisionally split and occurs only to exponent one.
    prime_sum = {x: before[min(count, len(small))] + 2*max(0, count-len(small))
                 for x, count in pi.items()}

    def rough_sum(x, start):
        """Sum over n=2,...,x whose prime factors exceed the first start primes."""
        total = prime_sum[x] - before[start]
        for i in range(start, len(small)):
            p = small[i]
            if p*p > x:
                break
            w = weights[i]
            if w == 0:
                continue
            if w == 1:
                total += rough_sum(x//p, i+1)
                continue
            power = p
            while power*p <= x:
                # The extra 1 accounts for p^(e+1) alone, alongside p^e times a rough cofactor.
                total += 2 * (1 + rough_sum(x//power, i+1))
                power *= p
        return total

    upper = 1 + rough_sum(bound, 0)
    individual = primitive_counts_small(root, small, weights)
    prefix = [0]
    for n in range(1, root+1):
        prefix.append(prefix[-1] + individual[n])
    return upper, prefix, pi


def direct_test():
    for d, bound in ((23, 100), (84, 769), (163, 2025), (4027, 6000)):
        primes = primes_through(bound)
        root = isqrt(bound)
        upper, prefix, pi = upper_at_square_root(d, bound, primes)
        assert all(count == bisect_right(primes, x) for x, count in pi.items())
        for cutoff in (root, 3*root, bound):
            weights = [prime_weight(d, p) if p <= cutoff else 2 for p in primes]
            exact = sum(primitive_counts_small(bound, primes, weights))
            correction = sum((2-prime_weight(d, p))*prefix[bound//p]
                             for p in primes if root < p <= cutoff)
            assert upper-correction == exact
    print("PASS quotient prime counts, prime-power recursion and individual coefficient sieve")


def certify(d, subgroup_size):
    bound = isqrt(d//3)
    root = isqrt(bound)
    primes = primes_through(root)
    initial, prefix, pi = upper_at_square_root(d, bound, primes)
    upper = initial
    first = {k: (root, upper) if upper < k*subgroup_size else None for k in (2, 3)}
    extra_primes = [] if first[2] else primes_through(20*root)[len(primes):]
    for p in extra_primes:
        if first[2]:
            break
        upper -= (2-prime_weight(d, p)) * prefix[bound//p]
        for k in (2, 3):
            if first[k] is None and upper < k*subgroup_size:
                first[k] = (p, upper)
    assert upper >= subgroup_size
    print("d, subgroup, norm bound, prime cutoff, initial upper, pi(norm bound)",
          [d, subgroup_size, bound, root, initial, pi[bound]], flush=True)
    print("first tested cutoff and upper below three and two times the subgroup",
          [first[3], first[2]], flush=True)
    return first


def check_reduced_forms():
    """Check the counting identities independently by enumerating canonical form coefficients."""
    windows = (1000, 4000, 16000)
    limit = 2*max(windows)
    squarefree = [True] * (limit+1)
    primes = primes_through(isqrt(limit))
    for p in primes:
        for n in range(p*p, limit+1, p*p):
            squarefree[n] = False
    cumulative = [0]
    for n in range(1, isqrt(limit//3)+1):
        cumulative.append(cumulative[-1] + squarefree[n])
    roots = [{} for _ in cumulative]
    for a in range(1, len(roots)):
        for b in range(1-a, a+1):
            roots[a].setdefault(b*b % (4*a), []).append(b)

    for window in windows:
        fields = complete = 0
        for d in range(window+1, 2*window+1):
            if not ((-d % 4 == 1 and squarefree[d]) or
                    (d % 4 == 0 and (-d//4) % 4 in (2, 3) and squarefree[d//4])):
                continue
            bound = isqrt(d//3)
            cutoff = isqrt(bound)
            ps = primes[:bisect_right(primes, bound)]
            ws = [prime_weight(d, p) for p in ps]
            counts = primitive_counts_small(bound, ps, ws)
            prefix = [0]
            h = 0
            for a in range(1, bound+1):
                bs = roots[a].get(-d % (4*a), [])
                assert len(bs) == counts[a]
                prefix.append(prefix[-1] + counts[a])
                for b in bs:
                    c = (b*b + d)//(4*a)
                    h += a < c or (a == c and b >= 0)
            assert prefix[isqrt(d//4)] <= h <= prefix[bound]
            chi = [1] * (bound+1)
            for p, w in zip(ps, ws):
                power = p
                while power <= bound:
                    for n in range(power, bound+1, power):
                        chi[n] *= w-1
                    power *= p
            assert prefix[bound] == sum(chi[n]*cumulative[bound//n] for n in range(1,bound+1))
            upper = sum(primitive_counts_small(bound, ps, [w if p <= cutoff else 2 for p,w in zip(ps,ws)]))
            lower = sum(primitive_counts_small(bound, ps, [w if p <= cutoff else 0 for p,w in zip(ps,ws)]))
            assert upper == prefix[bound] + sum((2-w)*prefix[bound//p] for p,w in zip(ps,ws) if p > cutoff)
            assert lower == prefix[bound] - sum(w*prefix[bound//p] for p,w in zip(ps,ws) if p > cutoff)
            fields += 1
            complete += upper < 2*h
        print("dyadic lower endpoint, fundamental fields, upper below twice exact class number",
              [window, fields, complete], flush=True)
    print("PASS reduced forms, ideal roots, squarefree convolution and both large-prime corrections")


if __name__ == "__main__":
    direct_test()
    check_reduced_forms()
    receipts = [certify(d, order) for d, order in FIELDS]
    assert all(r[3] for r in receipts)
    print("PASS the full 3-primary subgroup in every field")
    assert all(r[2] for r in receipts)
    print("PASS the full class group in every field")
