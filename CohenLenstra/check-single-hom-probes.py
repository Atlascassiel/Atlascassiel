"""Exact tests for one Hom count on all finite abelian p-groups of bounded target order."""

import argparse
from collections import defaultdict
from itertools import combinations


def partitions(n, largest=None):
    if n == 0:
        yield ()
        return
    largest = min(n, largest if largest is not None else n)
    for part in range(largest, 0, -1):
        for rest in partitions(n - part, part):
            yield (part,) + rest


def profile(group, level):
    return sum(min(part, level) for part in group)


def target_table(t):
    return [group for n in range(t + 1) for group in partitions(n)]


def score(group, weights):
    return sum(copies * profile(group, j) for j, copies in enumerate(weights, 1))


def separates_all_groups(t, weights, targets):
    """Count representations by all cyclic factor types, including sizes above the target bound."""
    assert len(weights) == t + 1 and weights[-1] > 0
    max_score = t * sum(weights)
    ways = [1] + [0] * max_score
    for j in range(1, t + 2):
        coin = score((j,), weights)
        for value in range(coin, max_score + 1):
            ways[value] = min(2, ways[value] + ways[value - coin])
    return all(ways[score(group, weights)] == 1 for group in targets)


def short_probe(t, targets):
    """Assign each equal-order pair to its last differing coordinate."""
    rows_by_size = defaultdict(list)
    for group in targets:
        rows_by_size[sum(group)].append(tuple(profile(group, j) for j in range(1, t)))
    constraints = [[] for _ in range(t - 1)]
    for rows in rows_by_size.values():
        for left, right in combinations(rows, 2):
            delta = tuple(x - y for x, y in zip(left, right))
            last = max(j for j, difference in enumerate(delta) if difference)
            constraints[last].append(delta)
    weights = []
    for j, differences in enumerate(constraints):
        forbidden = set()
        for delta in differences:
            earlier = sum(w * d for w, d in zip(weights, delta))
            forbidden_weight, rem = divmod(-earlier, delta[j])
            if rem == 0 and forbidden_weight >= 0:
                forbidden.add(forbidden_weight)
        weight = 0
        while weight in forbidden:
            weight += 1
        weights.append(weight)
    pair_count = sum(map(len, constraints))
    assert sum(weights) <= pair_count
    top = t * sum(weights) + 1
    return tuple(weights + [0, top]), pair_count


def minimum_probe(t, targets, upper):
    """Exhaust all smaller orders. Parts above t+1 can be truncated without losing separation."""
    candidates = 0
    for cost in range(t + 1, upper + 1):
        for other_parts in partitions(cost - t - 1, t + 1):
            probe = (t + 1,) + other_parts
            weights = tuple(probe.count(j) for j in range(1, t + 2))
            candidates += 1
            if separates_all_groups(t, weights, targets):
                return cost, weights, candidates
    raise AssertionError("certified upper bound did not give a separator")


def run(compact_through, optimal_through):
    for t in range(1, compact_through + 1):
        targets = target_table(t)
        weights, pairs = short_probe(t, targets)
        assert len({score(group, weights) for group in targets}) == len(targets)
        assert max(score(group, weights) for group in targets) < (t + 1) * weights[-1]
        cost = sum(j * w for j, w in enumerate(weights, 1))
        assert cost <= (t**2 + 2*t - 1)*pairs + t + 1
        if t <= 10:
            assert separates_all_groups(t, weights, targets)
        print(f"t={t} target types={len(targets)} same-size pairs={pairs} "
              f"greedy weights={weights} log_p(order)={cost}", flush=True)
        if t <= optimal_through:
            best, optimum, count = minimum_probe(t, targets, cost)
            print(f"  minimum log_p(order)={best} weights={optimum} "
                  f"exhausted candidates including witness={count}", flush=True)
    example = (1, 4, 16)
    assert score((2, 1), example) == 62
    assert score((2, 1), example) != score((3,), example)
    print("C9 x C3 at p=3 has radix-4 score 62", flush=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("--compact-through", type=int, default=15)
    parser.add_argument("--optimal-through", type=int, default=4)
    args = parser.parse_args()
    run(args.compact_through, args.optimal_through)
