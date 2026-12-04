"""Compare unbounded elementary 3-group surjection counts at small split-prime cutoffs."""

import argparse
from collections import Counter
import json
from math import prod
from pathlib import Path
import runpy


gen = runpy.run_path(str(Path(__file__).with_name("check-split-prime-generation.py")))
RANK_THREE_EXAMPLE = 3321607


def weights(rank):
    t = 3**rank
    return {k: prod(max(0, t-3**i) for i in range(k)) for k in (1, 2, 3)}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--limit", type=int, default=10000)
    parser.add_argument("--gp", default="gp", help="PARI/GP executable for independent certification")
    args = parser.parse_args()
    if args.limit < 3:
        parser.error("the discriminant limit must be at least three")
    cutoffs = (2, 5, 11, 23, 47)
    qs = sorted({q for q in range(3, args.limit+1) if gen["fundamental"](q)} | {RANK_THREE_EXAMPLE})
    certified = gen["pari_groups"](args.gp, qs)
    totals = {y: Counter() for y in cutoffs}
    reference = Counter()
    example = {}
    for q in qs:
        u = q % 2
        v = (q+u*u) // 4
        h, primary = certified[q]
        factors = primary.get(3, [])
        full = weights(len(factors))
        in_sample = q <= args.limit
        if in_sample:
            reference.update(full)
        for y in cutoffs:
            group, generators = gen["split_subgroup"](q, u, v, max_prime=y)
            marked_factors = gen["subgroup_structure"](q, u, v, group).get(3, [])
            marked = weights(len(marked_factors))
            index, remainder = divmod(h, len(group))
            assert not remainder
            fail = index % 3 == 0
            assert fail == (marked_factors != factors)
            if in_sample:
                row = totals[y]
                row["fields"] += 1
                row["missed_full_3_primary"] += fail
                for k in (1, 2, 3):
                    difference = full[k]-marked[k]
                    assert 0 <= difference <= (3**len(factors))**k
                    assert fail or difference == 0
                    row[f"rank_{k}_sum"] += marked[k]
                    row[f"rank_{k}_loss"] += difference
                    if fail:
                        cap_key = f"rank_{k}_single_field_cap"
                        row[cap_key] = max(row[cap_key], (3**len(factors))**k)
            if q == RANK_THREE_EXAMPLE:
                assert len(factors) == 3 and full[3] == 11232
                example[y] = {"full_factors": factors, "subgroup_factors": marked_factors,
                              "generators_prime_root": generators, "full_rank_three_weight": full[3],
                              "marked_rank_three_weight": marked[3]}
    for row in totals.values():
        for k in (1, 2, 3):
            assert row[f"rank_{k}_sum"] + row[f"rank_{k}_loss"] == reference[k]
            assert row[f"rank_{k}_loss"] <= row["missed_full_3_primary"] * row[f"rank_{k}_single_field_cap"]
    assert example[2]["marked_rank_three_weight"] == 0
    print(json.dumps({"through": args.limit, "pari_certified_including_example": len(certified),
                      "full_sample_surjection_sums_by_target_rank": reference,
                      "finite_prime_cutoffs": totals,
                      "example_discriminant": -RANK_THREE_EXAMPLE, "example": example}, indent=2))


if __name__ == "__main__":
    main()
