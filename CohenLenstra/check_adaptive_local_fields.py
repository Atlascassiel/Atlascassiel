"""Find the smallest possible number of finite-sample errors from local quadratic tests."""

import json
import subprocess
from collections import Counter, defaultdict
from functools import cache
from itertools import combinations
from math import factorial, prod
from pathlib import Path

HERE = Path(__file__).resolve().parent
LIMIT = 200_000
PRIMES = (2, 3, 5, 7, 11, 13, 17, 19)
BUDGET = 210


def records():
    commands = f'read("adaptive_local_fields.gp");\nadaptive_field_records({LIMIT});\n'
    result = subprocess.run(["gp", "-fq", "-s", "256M"], input=commands, text=True,
                            cwd=HERE, capture_output=True, check=True)
    if result.stderr.strip():
        raise RuntimeError(result.stderr[-1500:])
    *raw, last = result.stdout.splitlines()
    assert last == f"COMPLETE {len(raw)}" and raw
    fields = [tuple(json.loads(line)) for line in raw]
    assert len({d for d, _, _ in fields}) == len(fields)
    return fields


def local_type(disc, p):
    """Return the unramified sign or the full ramified square class of a fundamental D."""
    if p == 2:
        v, unit = 0, disc
        while unit % 2 == 0:
            v += 1
            unit //= 2
        tag = (v % 2, unit % 8)
        if tag == (0, 1):
            return "S"
        if tag == (0, 5):
            return "I"
        return f"R{tag[0]}:{tag[1]}"
    if disc % p:
        return "S" if pow(disc, (p - 1) // 2, p) == 1 else "I"
    assert disc % (p*p)
    return "R+" if pow(disc // p, (p - 1) // 2, p) == 1 else "R-"


def census(fields):
    signatures = Counter()
    for d, h, torsion in fields:
        sign = tuple(local_type(-d, p) for p in PRIMES)
        elementary = int(h % 9 == 0 and h % 27 != 0 and torsion == 9)
        signatures[sign, torsion == 1, elementary, torsion-1] += 1
    return signatures


def alternate_ranks(fields, primes):
    """Realize both endpoint assignments on the same discriminants and local algebras."""
    cells = defaultdict(list)
    for d, _, torsion in fields:
        assert torsion in (1, 3, 9)
        cells[tuple(local_type(-d, p) for p in primes)].append((d, torsion-1))
    zeros = [0, 0]
    for rows in cells.values():
        rows.sort()
        n = len(rows)
        actual_marks = sum(w for _, w in rows)
        s, remainder = divmod(actual_marks, 2)
        assert remainder == 0
        least = max(0, (s-n+2)//3)
        greatest = s//4
        assert least <= sum(w == 8 for _, w in rows) <= greatest
        for index, j in enumerate((least, greatest)):
            one = s-4*j
            zero = n-one-j
            # In order of |D| give the first zero fields rank 0, the next one rank 1.
            assigned = [0]*zero + [2]*one + [8]*j
            assert min(zero, one, j) >= 0 and len(assigned) == n
            assert sum(w for _, w in zip(rows, assigned, strict=True)) == actual_marks
            zeros[index] += zero
    print("Exact alternatives on", primes, "cells", len(cells), "possible trivial counts", *zeros)


def best_local_tests(signatures, pooled, *, report_reversal=False):
    subsets = [s for k in range(len(PRIMES)+1) for s in combinations(range(len(PRIMES)), k)
               if prod(PRIMES[j] for j in s) <= BUDGET]
    catalog = set(subsets)
    cells = {s: defaultdict(lambda: [0, 0]) for s in subsets}
    for (signature, trivial, _, _), count in signatures.items():
        sig = tuple(x[:1] for x in signature) if pooled else signature
        for s in subsets:
            cells[s][tuple(sig[j] for j in s)][int(trivial)] += count
    extensions = {s: [j for j in range(len(PRIMES)) if j not in s
                      and tuple(sorted((*s, j))) in catalog] for s in subsets}
    # Project each finer cell to its unique parent after dropping the new query.
    children = defaultdict(list)
    for t in subsets:
        for i, j in enumerate(t):
            s = t[:i] + t[i+1:]
            for tags in cells[t]:
                children[s, tags[:i]+tags[i+1:], j].append((t, tags))

    @cache
    def minimize(s, tags):
        stop = min(cells[s][tags])
        choices = [sum(minimize(t, labels) for t, labels in children[s, tags, j])
                   for j in extensions[s]]
        return min([stop, *choices])

    def realize(s, tags):
        nontrivial, trivial = cells[s][tags]
        score = minimize(s, tags)
        if score == min(nontrivial, trivial):
            return trivial >= nontrivial
        for j in extensions[s]:
            next_cells = children[s, tags, j]
            if sum(minimize(t, labels) for t, labels in next_cells) == score:
                return j, {labels[t.index(j)]: realize(t, labels) for t, labels in next_cells}
        raise AssertionError("No admissible rule realizes the minimum")

    fixed, best = min((sum(min(counts) for counts in cells[s].values()), s) for s in subsets)
    adaptive = minimize((), ())
    base = min(cells[()][()])
    assert 0 <= adaptive <= fixed <= base
    if report_reversal:
        # A single observed cell on which nontrivial wins also improves a fixed-list rule.
        reversals = [(prod(PRIMES[j] for j in s), -(no-yes), tuple(PRIMES[j] for j in s),
                      labels, no, yes) for s in subsets for labels, (no, yes) in cells[s].items()
                     if no > yes]
        print("First strict reversal by prime product (product, negative margin, primes, types, nontrivial, trivial)",
              min(reversals) if reversals else None)
    # Replay one optimal rule on the original field signatures.
    tree = realize((), ())
    errors = Counter()
    for (signature, trivial, _, _), count in signatures.items():
        node, used = tree, []
        while type(node) is not bool:
            j, branches = node
            used.append(PRIMES[j])
            tag = signature[j]
            node = branches[tag[:1] if pooled else tag]
        assert len(used) == len(set(used)) and prod(used) <= BUDGET
        if node != trivial:
            errors[node] += count
    assert errors[True] + errors[False] == adaptive
    # Check the general tree-size bound for this exact budget.
    maxdepth = max(map(len, subsets))
    assert factorial(maxdepth+1) <= BUDGET
    root = "stop" if type(tree) is bool else PRIMES[tree[0]]
    return adaptive, fixed, tuple(PRIMES[j] for j in best), base, root, errors[True], errors[False]


def main():
    fields = records()
    signatures = census(fields)
    ranks = Counter(t for _, _, t in fields)
    excess = sum((t-3)*n for t, n in ranks.items() if t >= 9)
    marks = sum((t-1)*n for t, n in ranks.items())
    assert 2*ranks[1] == 2*len(fields) - marks + excess
    print("All fields, trivial, exact C3 x C3, nonzero cubic characters",
          len(fields), sum(t == 1 for _, _, t in fields),
          sum(n*e for (_, _, e, _), n in signatures.items()), marks)
    print("Three-torsion sizes and field counts", sorted(ranks.items()), "higher-rank excess", excess)
    for pooled in (True, False):
        print("Pooled" if pooled else "Full local types",
              "adaptive errors, fixed errors, fixed primes, no-test errors, root, false positives, false negatives",
              best_local_tests(signatures, pooled, report_reversal=True))
    extremes = Counter()
    for (signature, trivial, elementary, marks_d), count in signatures.items():
        if trivial or marks_d >= 8:
            extremes[signature, marks_d >= 8, elementary, marks_d] += count
    print("Distinguish rank at least two from rank zero, ignoring rank one (full algebras)",
          best_local_tests(extremes, False))
    inert = [row for row in fields if all(local_type(-row[0], p) == "I" for p in (2, 5, 11))]
    yes = [d for d, _, t in inert if t == 1]
    no = [d for d, _, t in inert if t != 1]
    assert len(yes) + len(no) == len(inert) and yes and no
    print("Inert at 2, 5, 11: trivial, nontrivial, first discriminant of each",
          len(yes), len(no), -yes[0], -no[0])
    for probes in (PRIMES[:4], PRIMES):
        alternate_ranks(fields, probes)


if __name__ == "__main__":
    main()
