"""Check which joint group frequencies separate torsion-size counts can recover."""

from fractions import Fraction


def partitions(total, largest=None):
    if total == 0:
        yield ()
        return
    if largest is None:
        largest = total
    for part in range(min(total, largest), 0, -1):
        for tail in partitions(total - part, part):
            yield (part,) + tail


def torsion_log(shape, level):
    return sum(min(e, level) for e in shape)


def indicator_rows(shapes, levels):
    rows = []
    for level in levels:
        labels = [torsion_log(shape, level) for shape in shapes]
        for size in sorted(set(labels)):
            rows.append([int(label == size) for label in labels])
    return rows


def rational_rank(rows):
    basis = {}
    for row in rows:
        values = list(map(Fraction, row))
        for index, pivot in sorted(basis.items()):
            scale = values[index]
            if scale:
                values = [x - scale * y for x, y in zip(values, pivot)]
        leading = next((i for i, x in enumerate(values) if x), None)
        if leading is not None:
            basis[leading] = [x / values[leading] for x in values]
    return len(basis)


def first_failure(condition, ceiling):
    for n in range(1, ceiling + 1):
        blocks = {}
        for shape in partitions(n):
            blocks.setdefault(condition(shape), []).append(shape)
        for key, block in blocks.items():
            if rational_rank(indicator_rows(block, range(1, n + 1))) < len(block):
                return n, key
    raise AssertionError("Expected an ambiguous pair of distributions")


def main():
    for n in range(1, 7):
        shapes = list(partitions(n))
        all_levels = indicator_rows(shapes, range(1, n + 1))
        rank = rational_rank(all_levels)
        if n <= 5:
            assert rational_rank(indicator_rows(shapes, [1, 2])) == len(shapes)
        else:
            assert rank == len(shapes) - 1
            direction = {
                (2, 2, 1, 1): 1, (3, 2, 1): 1,
                (3, 1, 1, 1): -1, (2, 2, 2): -1,
            }
            coeffs = [direction.get(shape, 0) for shape in shapes]
            assert all(sum(a * b for a, b in zip(row, coeffs)) == 0 for row in all_levels)
            for p in [2, 3, 5, 7, 11]:
                mixed = [p ** (torsion_log(s, 1) + torsion_log(s, 2)) for s in shapes]
                assert rational_rank(all_levels + [mixed]) == len(shapes)
                assert sum(a * b for a, b in zip(mixed, coeffs)) == p**8 * (p - 1)**2
        print(f"order exponent {n}: {len(shapes)} types, all scalar counts have rank {rank}")
    assert first_failure(lambda s: (), 6) == (6, ())
    assert first_failure(len, 10) == (10, 4)
    assert first_failure(lambda s: (len(s), max(s)), 14) == (14, (5, 4))
    print("First ambiguities at fixed order, fixed order/rank, and fixed order/rank/exponent: 6, 10, 14.")


if __name__ == "__main__":
    main()
