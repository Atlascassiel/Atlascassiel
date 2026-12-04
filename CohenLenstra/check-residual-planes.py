"""Count residual two-planes and bound loss from short pairs in three-dimensional spaces."""

import argparse
from collections import Counter
from itertools import combinations
import json
from pathlib import Path
import runpy


ROOT = Path(__file__).resolve().parent
pairs = runpy.run_path(str(ROOT / "check-common-factor-pairs.py"))
classes = runpy.run_path(str(ROOT / "check-split-prime-generation.py"))
windows = runpy.run_path(str(ROOT / "check-cubic-collision-windows.py"))
ideals = pairs["ideals"]


def order_three_lines(d, class_number):
    u = d % 2
    v = (d+u*u)//4
    group = classes["all_reduced_classes"](d, u)
    if class_number is not None:
        assert len(group) == class_number
    lines = set()
    for ideal in group:
        if ideal == (1,0) or classes["class_power"](d,u,v,ideal,3) != (1,0):
            continue
        a,b,_ = ideals["reduced_form"](d,u,ideal)
        lines.add((a,abs(b)))
    return sorted(lines)


def plane_counts(d, labels):
    X = 1 << ((d-1).bit_length()-1)
    u = d % 2
    v = (d+u*u)//4
    roots = {form:(form[0],((form[1]-u)//2) % form[0]) for form in labels}
    generators = {form:pairs["generator"](d,form) for form in labels}

    def product(left, right, conjugate=False):
        a,t = roots[right]
        other = (a, (-u-t) % a) if conjugate else (a,t)
        primitive = ideals["primitive_product"](u,v,roots[left],other)
        norm,middle,_ = ideals["reduced_form"](d,u,primitive)
        return norm,abs(middle)

    def plane_from_pair(left, right):
        return frozenset((left,right,product(left,right),product(left,right,True)))

    kept_per_plane = Counter()
    pairs_per_plane = Counter()
    planes_with_short_pair = set()
    short_pairs = 0
    for left,right in combinations(labels,2):
        a,b = left[0],right[0]
        r,minus,plus,t = pairs["check_pair"](d,generators[left],generators[right])
        s = max(minus,plus)
        plane = plane_from_pair(left,right)
        assert len(plane) == 4 and plane.issubset(roots)
        pairs_per_plane[plane] += 1
        short = (a*b)**60 <= X**49
        large_common_norm = (r*r*s)**60 >= X**16
        both_scales = (r*s)**60*t**40 >= X**11 and (r*s*s*t**3)**60 >= X**31
        kept_per_plane[plane] += not (short or large_common_norm or both_scales)
        if (a*b)**40 <= X**27:
            short_pairs += 1
            planes_with_short_pair.add(plane)

    torsion = 2*len(labels)+1
    assert 48*len(pairs_per_plane) == (torsion-1)*(torsion-3)
    assert all(n == 6 for n in pairs_per_plane.values())
    hit_spaces = set()
    for plane in planes_with_short_pair:
        extensions = Counter()
        for extra in roots.keys()-plane:
            space = set(plane) | {extra}
            for line in plane:
                space.add(product(line,extra))
                space.add(product(line,extra,True))
            assert len(space) == 13 and space.issubset(roots)
            extensions[frozenset(space)] += 1
        assert all(n == 9 for n in extensions.values())
        assert 18*len(extensions) == torsion-9
        hit_spaces.update(extensions)
    assert 11232*len(hit_spaces) <= 624*(torsion-9)*short_pairs
    kept_planes = sorted(sorted(plane) for plane,k in kept_per_plane.items() if k == 6)
    return {"D":-d, "X":X, "lines":len(labels), "planes":len(pairs_per_plane),
            "kept_pairs_per_plane":dict(sorted(Counter(kept_per_plane.values()).items())),
            "kept_planes":len(kept_planes), "first_kept_plane":kept_planes[0] if kept_planes else None,
            "short_pairs_for_triples":short_pairs, "three_spaces_hit":len(hit_spaces)}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--gp", help="certify the full class group of each field selected for plane counting")
    parser.add_argument("--large-max-power", type=int, default=23, help="largest lower dyadic exponent in the rank-three search")
    args = parser.parse_args()
    if not 21 <= args.large_max_power <= 23:
        parser.error("large-max-power must be between 21 and 23")
    small = {}
    fundamental = pairs["fundamentals"](2**17)
    for k in range(10,17):
        for d,labels in pairs["marked_forms"](2**k,2**(k+1),fundamental).items():
            if len(labels) >= 2:
                assert len(set(labels)) == len(labels)
                small[d] = sorted(labels)
    high_marks = {}
    for k in range(21,args.large_max_power+1):
        _,counts,_ = windows["coefficient_counts"](2**k,2**(k+1),())
        high_marks.update((d,n) for d,n in counts.items() if n>=13)
        del counts
    selected = sorted(small.keys() | high_marks.keys())
    certified = pairs["pari_groups"](args.gp,selected) if args.gp else {}
    totals = {"small":Counter(), "large":Counter()}
    examples = {}
    for d in selected:
        h,parts = certified.get(d,(None,{}))
        labels = order_three_lines(d,h)
        if d in small:
            assert labels == small[d]
            bucket = totals["small"]
        else:
            assert len(labels) == high_marks[d]
            bucket = totals["large"]
        if certified:
            assert 2*len(labels)+1 == 3**len(parts[3])
        row = plane_counts(d,labels)
        bucket["fields"] += 1
        bucket["planes"] += row["planes"]
        bucket["individual_pairs_keeping_all_tests"] += sum(k*n for k,n in row["kept_pairs_per_plane"].items())
        bucket["whole_planes_retained"] += row["kept_planes"]
        bucket["short_pairs_for_triples"] += row["short_pairs_for_triples"]
        bucket["three_spaces_hit"] += row["three_spaces_hit"]
        if d in (45131,3321607,3640387) or (row["three_spaces_hit"] and "short_triple" not in examples):
            examples[str(-d) if not row["three_spaces_hit"] or d in (45131,3321607,3640387) else "short_triple"] = row
    report = {"small_d_interval":[1024,131072], "large_d_interval":[2**21,2**(args.large_max_power+1)],
              "pari_certified_selected_fields":len(certified), "totals":totals, "examples":examples}
    print(json.dumps(report,indent=2))


if __name__ == "__main__":
    main()
