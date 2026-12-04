"""Recover quadratic class groups by integer norm equations and compare with PARI/GP."""

import argparse
import json
import math
import subprocess
from collections import Counter
from functools import cache


def fundamental(q):
    d = -q
    if d % 4 != 1:
        if d % 4 or (d // 4) % 4 not in (2, 3):
            return False
        d //= 4
    return all(d % (k * k) for k in range(2, math.isqrt(-d) + 1))


def extended_gcd(a, b):
    if b == 0:
        return abs(a), (1 if a >= 0 else -1), 0
    g, x, y = extended_gcd(b, a % b)
    return g, y, x - (a // b) * y


def primitive_product(u, v, left, right):
    a, t = left
    b, s = right
    ab_gcd, i, j = extended_gcd(a, b)
    content, k, l = extended_gcd(ab_gcd, t + s + u)
    horizontal = k * (i*a*s + j*b*t) + l*(t*s - v)
    n, rem = divmod(a*b, content**2)
    assert rem == 0 and horizontal % content == 0
    root = (horizontal // content) % n
    assert (root**2 + u*root + v) % n == 0
    return n, root


def witness(q, u, v, left, right):
    a, t = left
    b, s = right
    for y in range(math.isqrt(4*a*b // q) + 1):
        radicand = 4*a*b - q*y*y
        root = math.isqrt(radicand)
        if root*root != radicand:
            continue
        for trace in (root, -root):
            x, parity = divmod(trace - u*y, 2)
            vertical = x + (s+u)*y
            if (parity == 0 and (x-t*y) % a == 0 and vertical % b == 0
                    and (s*x - v*y - t*vertical) % (a*b) == 0):
                return x, y
    return None


def product_witness(q, u, v, left, right, target):
    a, t = left
    b, s = right
    c, r = target
    n = a*b
    generators = ((n, 0), (a*s, a), (b*t, b), (t*s-v, t+s+u))
    for y in range(math.isqrt(4*n*c // q)+1):
        radicand = 4*n*c-q*y*y
        root = math.isqrt(radicand)
        if root*root != radicand:
            continue
        for trace in (root, -root):
            x, parity = divmod(trace-u*y, 2)
            if parity:
                continue
            for re, im in generators:
                horizontal = x*re-v*y*im
                vertical = y*re+(x+u*y)*im
                if vertical % n or (horizontal-r*vertical) % (n*c):
                    break
            else:
                return x, y
    return None


def norm_equation_possible(q, u, norm):
    """Check only for an integral element of this norm in the maximal order."""
    for y in range(math.isqrt(4*norm // q)+1):
        square = 4*norm-q*y*y
        root = math.isqrt(square)
        if root*root == square and (root-u*y) % 2 == 0:
            return True
    return False


def power_witness(q, u, v, ideal, exponent):
    """A norm witness and all coordinate divisibilities for [ideal]^exponent = 1."""
    a, t = ideal
    norm = a**exponent
    if exponent % 2 and a > 1 and 4*norm < q:
        return None
    for y in range(math.isqrt(4*norm // q)+1):
        discriminant = 4*norm-q*y*y
        root = math.isqrt(discriminant)
        if root*root != discriminant:
            continue
        for trace in (root, -root):
            x, parity = divmod(trace-u*y, 2)
            if parity:
                continue
            horizontal, vertical = x, y
            for _ in range(exponent):
                # Multiply by t+omega and divide by a at each level.
                next_x, rem_x = divmod(t*horizontal-v*vertical, a)
                next_y, rem_y = divmod(horizontal+(t+u)*vertical, a)
                if rem_x or rem_y:
                    break
                horizontal, vertical = next_x, next_y
            else:
                return x, y
    return None


def lifted_power_witness(q, u, v, ideal, exponent):
    """Test a power at a simple quadratic root using one linear congruence."""
    a, t = ideal
    assert exponent >= 1 and math.gcd(a, 2*t+u) == 1
    r = (t+u) % a
    modulus = a
    for _ in range(1, exponent):
        residual, remainder = divmod(r*r-u*r+v, modulus)
        assert remainder == 0
        correction = -residual * pow(2*r-u, -1, a) % a
        r += modulus*correction
        modulus *= a
    assert (r*r-u*r+v) % modulus == 0 and (r-t-u) % a == 0
    for y in range(math.isqrt(4*modulus // q)+1):
        square = 4*modulus-q*y*y
        root = math.isqrt(square)
        if root*root != square:
            continue
        for trace in (root, -root):
            x, parity = divmod(trace-u*y, 2)
            if parity == 0 and (x+r*y) % modulus == 0:
                return x, y
    return None


def reduced_form(q, u, ideal):
    """Independent Gauss reduction, used solely to check each returned class."""
    a, t = ideal
    b = 2*t + u
    while True:
        b = a - ((a-b) % (2*a))
        c, rem = divmod(q+b*b, 4*a)
        assert rem == 0
        if a <= c:
            return a, (abs(b) if a == c else b), c
        a, b = c, -b


def primes(n):
    result = []
    p = 2
    while p*p <= n:
        if n % p == 0:
            result.append(p)
            while n % p == 0:
                n //= p
        p += 1
    if n > 1:
        result.append(n)
    return result


def primary_from_orders(orders):
    h = len(orders)
    primary = {}
    for p in primes(h):
        ranks, power, previous = [], 1, 1
        while h % (power*p) == 0:
            power *= p
            killed = sum(power % n == 0 for n in orders)
            rank, ratio = 0, killed // previous
            assert killed % previous == 0
            while ratio % p == 0:
                rank += 1
                ratio //= p
            assert ratio == 1 and (not ranks or rank <= ranks[-1])
            ranks.append(rank)
            previous = killed
        ranks.append(0)
        primary[p] = sorted((p**k for k in range(1, len(ranks))
                             for _ in range(ranks[k-1] - ranks[k])), reverse=True)
    assert math.prod(n for group in primary.values() for n in group) == h
    return primary


def table_power(table, base, exponent):
    """Raise a class to an integer power in the certified multiplication table."""
    result = 0
    while exponent:
        if exponent % 2:
            result = table[result][base]
        base = table[base][base]
        exponent //= 2
    return result


def field(q):
    u = q % 2
    v = (q + u*u) // 4
    bound = math.isqrt(4*q) // 3
    ideals = [(a, t) for a in range(1, bound+1) for t in range(a)
              if (t*t + u*t + v) % a == 0]
    reps, by_ideal, known_forms = [], {}, {}
    for ideal in ideals:
        index = next((i for i, rep in enumerate(reps)
                      if witness(q, u, v, ideal, rep) is not None), len(reps))
        form = reduced_form(q, u, ideal)
        assert known_forms.setdefault(form, index) == index
        if index == len(reps):
            reps.append(ideal)
        else:
            assert reduced_form(q, u, reps[index]) == form
        by_ideal[ideal] = index
    assert len(known_forms) == len(reps) and reps[0] == (1, 0)
    @cache
    def index_of(product):
        if product in by_ideal:
            return by_ideal[product]
        matches = []
        for i, rep in enumerate(reps):
            answer = witness(q, u, v, product, rep)
            if answer is not None:
                matches.append(i)
        assert len(matches) == 1 and known_forms[reduced_form(q, u, product)] == matches[0]
        return matches[0]

    h = len(reps)
    max_y = 0
    table = [[0]*h for _ in reps]
    for i, left in enumerate(reps):
        for j in range(i+1):
            product = primitive_product(u, v, left, reps[j])
            result = index_of(product)
            certificate = product_witness(q, u, v, left, reps[j], reps[result])
            assert certificate is not None
            assert 729*certificate[1]**4 <= 1024*q
            max_y = max(max_y, certificate[1])
            table[i][j] = table[j][i] = result
    assert table[0] == list(range(h))
    for row in table:
        assert len(set(row)) == h
    for i, row in enumerate(table):
        for j, ij in enumerate(row):
            assert all(table[ij][k] == row[jk] for k, jk in enumerate(table[j]))
    orders = []
    for i, row in enumerate(table):
        cur = 0
        for order in range(1, h+1):
            cur = row[cur]
            if cur == 0:
                break
        else:
            raise AssertionError((q, i, "missing order"))
        assert h % order == 0
        orders.append(order)
    cube_classes = 0
    for i, (a, t) in enumerate(reps):
        certificate = product_witness(q, u, v, (a, t), (a, t), (a, -t-u))
        assert (certificate is not None) == (3 % orders[i] == 0)
        if certificate is not None:
            assert 729*certificate[1]**4 <= 1024*q
            cube_classes += 1
    lifted = {}
    small_norm = {}
    separation = {}
    layers = {}
    exponents = (1, 2, 3, 5, 7, 9) if q <= 500 else (1, 2, 3, 5)
    for exponent in exponents:
        total = 0
        simple_count = simple_killed = 0
        below = shared_below = killed_below = 0
        for ideal, order in zip(reps, orders):
            found = power_witness(q, u, v, ideal, exponent) is not None
            assert found == (exponent % order == 0), (q, ideal, exponent, order)
            a, t = ideal
            if a > 1 and 4*a**exponent < q:
                below += 1
                shared_below += math.gcd(a, q) > 1
                if found:
                    assert exponent % 2 == 0 and order in (1, 2), (q, ideal, exponent, order)
                    killed_below += 1
            if math.gcd(a, 2*t+u) == 1:
                single = lifted_power_witness(q, u, v, ideal, exponent) is not None
                assert single == found, (q, ideal, exponent)
                simple_count += 1
                if single and a > 1:
                    assert q <= 4*a**exponent, (q, ideal, exponent)
                simple_killed += single
            total += found
        layers[exponent] = total
        lifted[exponent] = (simple_count, simple_killed)
        small_norm[exponent] = (below, shared_below, killed_below)
        if exponent % 2:
            # Distinct normalized primitive roots in this range must have distinct powers.
            cutoff = 0
            while 4*(cutoff+1)**(2*exponent) < q:
                cutoff += 1
            small = [i for i in ideals if i[0] <= cutoff]
            powers = [table_power(table, by_ideal[i], exponent) for i in small]
            assert len(set(powers)) == len(small) and len(small)*total <= h, (q, exponent)
            separation[exponent] = (cutoff, len(small), total)
    assert layers[1] == 1 and layers[3] == cube_classes
    order_square = {}
    for p in (3, 5, 7):
        deep_count = sum(table_power(table, i, p**3) == 0 for i in range(h))
        selected = deep_count == p*p
        assert selected == (h % (p*p) == 0 and h % (p**3) != 0)
        if selected:
            shallow_count = sum(table_power(table, i, p) == 0 for i in range(h))
            assert shallow_count in (p, p*p)
            assert p not in layers or shallow_count == layers[p]
            order_square[p] = shallow_count
    norm_only = {}
    for p in (3, 5):
        possible = {a for a in {ideal[0] for ideal in reps} if norm_equation_possible(q, u, a**p)}
        norm_only[p] = sum(a in possible for a, t in reps)
        assert norm_only[p] >= layers[p]
    return h, primary_from_orders(orders), len(ideals), max_y, cube_classes, layers, order_square, norm_only, lifted, small_norm, separation


def pari_groups(gp, qs):
    program = ("default(parisizemax,500000000);\n"
               + "ds=[" + ",".join(str(-q) for q in qs) + "];\n"
               + 'for(i=1,#ds,D=ds[i];u=D%2;B=bnfinit(x^2-u*x+(u^2-D)/4);'
                 'if(!bnfcertify(B),error("certification failed"));print([D,B.no,B.cyc]))\n')
    run = subprocess.run([gp, "-qf"], input=program, text=True, capture_output=True, check=True)
    rows = [json.loads(line) for line in run.stdout.splitlines() if line.startswith("[")]
    assert len(rows) == len(qs), run.stderr
    expected = {}
    for d, h, cyclic in rows:
        primary = {}
        for p in primes(h):
            factors = []
            for n in cyclic:
                power = 1
                while n % p == 0:
                    n //= p
                    power *= p
                if power > 1:
                    factors.append(power)
            primary[p] = sorted(factors, reverse=True)
        expected[-d] = h, primary
    return expected


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--limit", type=int, default=10000)
    parser.add_argument("--gp", help="also certify every maximal-order group with this GP executable")
    args = parser.parse_args()
    examples = [84, 3896, 3956, 4027, 12451]
    qs = sorted(set(q for q in range(3, args.limit+1) if fundamental(q)) | set(examples))
    assert all(fundamental(q) for q in qs)
    expected = pari_groups(args.gp, qs) if args.gp else {}
    stats = Counter()
    distribution = {p: Counter() for p in (3, 5, 7)}
    cubic = Counter()
    layer_totals = {}
    lifted_totals = {}
    small_norm_totals = {}
    separation_totals = {}
    conditional = {p: Counter() for p in (3, 5, 7)}
    norm_only_counts = {p: Counter() for p in (3, 5)}
    shown = {}
    for q in qs:
        h, primary, candidates, max_y, cube_classes, layers, order_square, norm_only, lifted, small_norm, separation = field(q)
        if expected:
            assert (h, primary) == expected[q], (q, h, primary, expected[q])
        stats["fields"] += 1
        stats["classes"] += h
        stats["ideals"] += candidates
        stats["table_entries"] += h*h
        stats["max_product_y"] = max(stats["max_product_y"], max_y)
        if q <= args.limit:
            stats["fields_through_limit"] += 1
            for exponent, killed in layers.items():
                totals = layer_totals.setdefault(exponent, {"fields": 0, "classes_tested": 0, "killed": 0})
                totals["fields"] += 1
                totals["classes_tested"] += h
                totals["killed"] += killed
            for exponent, (cutoff, count, kernel) in separation.items():
                totals = separation_totals.setdefault(exponent, {"fields": 0, "primitive_roots": 0,
                    "strict_improvement_over_class_number": 0, "sharp_positive_bounds": 0,
                    "max_primitive_roots": 0, "proved_cyclic_order_p_squared": 0, "example": None})
                totals["fields"] += 1
                totals["primitive_roots"] += count
                totals["strict_improvement_over_class_number"] += count > 1
                totals["sharp_positive_bounds"] += count*kernel == h
                if exponent in (3, 5) and exponent in order_square and h < count*exponent**2:
                    assert kernel == exponent and primary[exponent] == [exponent**2]
                    totals["proved_cyclic_order_p_squared"] += 1
                if count > totals["max_primitive_roots"]:
                    totals["max_primitive_roots"] = count
                    totals["example"] = {"D": -q, "cutoff": cutoff, "h": h, "kernel": kernel}
            for exponent, (below, ramified, killed) in small_norm.items():
                totals = small_norm_totals.setdefault(exponent, {"below_bound": 0, "below_sharing_discriminant": 0, "killed_below": 0})
                totals["below_bound"] += below
                totals["below_sharing_discriminant"] += ramified
                totals["killed_below"] += killed
            for exponent, (tested, killed) in lifted.items():
                totals = lifted_totals.setdefault(exponent, {"representatives_tested": 0, "killed": 0})
                totals["representatives_tested"] += tested
                totals["killed"] += killed
            for p, possible_count in norm_only.items():
                extra = possible_count-layers[p]
                norm_only_counts[p]["passed"] += layers[p]
                norm_only_counts[p]["norm_only"] += possible_count
                norm_only_counts[p]["extra"] += extra
                norm_only_counts[p]["fields_with_extra"] += int(extra != 0)
            for p, killed in order_square.items():
                conditional[p]["selected_fields"] += 1
                conditional[p]["classes_killed_by_prime"] += killed
                conditional[p]["elementary_groups"] += int(killed == p*p)
            cubic["classes_killed_by_three"] += cube_classes
            cubic["ordered_independent_pairs"] += (cube_classes-1)*(cube_classes-3)
            if h % 9 == 0 and h % 27:
                cubic["fields_with_three_part_of_order_nine"] += 1
                cubic["classes_killed_by_three_in_these_fields"] += cube_classes
            for p, counts in distribution.items():
                kind = " x ".join(str(n) for n in primary.get(p, [])) or "1"
                counts[kind] += 1
        if q in examples:
            shown[-q] = {"h": h, "primary": primary, "candidates": candidates, "killed_by_power": layers, "order_square_by_one_layer": order_square}
    assert all(sum(counts.values()) == stats["fields_through_limit"]
               for counts in distribution.values())
    print(json.dumps({"through": args.limit, "pari_certified": len(expected),
                      "counts": stats, "primary_types_through_limit": distribution,
                      "cubic_witnesses_through_limit": cubic, "power_witnesses": layer_totals,
                      "order_square_by_one_layer": conditional, "norm_only_comparison": norm_only_counts,
                      "lifted_simple_root": lifted_totals, "all_ideal_norm_bound": small_norm_totals,
                      "odd_power_separation": separation_totals,
                      "examples": shown}, indent=2))


if __name__ == "__main__":
    main()
