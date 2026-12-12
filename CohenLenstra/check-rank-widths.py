"""Test a choice of widths in four windows and apply it to the next window."""
import json
import runpy
from collections import Counter
from hashlib import sha256
from pathlib import Path

root = Path(__file__).resolve().parent
for name, digest in {
    "check-rank-lift.py": "340a0c5c5275019c21a044f3743a9a249883ac3b8d16b8aea9fd158c8a4495ae",
    "RankWindowCheck.json": "2dcb0027d462d01bf303a57334af39a76fe520089d9c0995053f98f7f5d6156d",
    "RankLiftCheck.json": "88dd5cb7f4c2051bfdd918bf59229d7d3b078ed8bf25f227276c81e2b9fa88a6",
}.items():
    assert sha256((root/name).read_bytes()).hexdigest() == digest
L = runpy.run_path(str(root/"check-rank-lift.py"))
W = L["window"]
I = W["I"]


def fields(start,end):
    sample = []
    ranks = Counter()
    for d in range(start,end):
        if I["ideals"]["fundamental"](d):
            T = 1+2*len(I["planes"]["order_three_lines"](d,None))
            assert T in (1,3,9)
            ranks[T] += 1
            if T == 9:
                sample.append(-d)
    return sample, ranks


def compare(start,end,widths):
    sample, ranks = fields(start,end)
    totals = {}
    counts = {}
    detected = set()
    for R in widths:
        total = Counter()
        present = set()
        for D in sample:
            X = 1<<((-D).bit_length()-1)
            base = W["census"](X,R,-D)
            extra = L["census"](-D,R)
            assert base["rank"] == 2 and extra["T"] == 9
            n = base["pair_count"]+extra["extra"]
            score = W["score"](n,R)
            counts.setdefault(str(D),[]).append([base["pair_count"],extra["extra"]])
            total.update(successes=n, lifted=extra["extra"], score=score,
                         detected=int(n > 0), exact=int(score == 6))
            if n:
                present.add(D)
        totals[str(R)] = dict(totals=total, missed=sorted(set(sample)-present),
                              new=sorted(present-detected) if detected else [],
                              lost=sorted(detected-present))
        detected |= present
    pairs = {}
    for mask in range(1,1<<len(widths)):
        ix = [i for i in range(len(widths)) if mask & (1<<i)]
        key = "+".join(str(widths[i]) for i in ix)
        missed = []
        prior = []
        scores = 0
        for D in sample:
            row = counts[str(D)]
            score = max(W["score"](sum(row[i]),widths[i]) for i in ix)
            assert score in (0,6)
            scores += score
            if score == 0:
                missed.append(D)
            if not any(row[i][0] for i in ix):
                prior.append(D)
        pairs[key] = dict(score=scores, missed=sorted(missed),
                          detected=len(sample)-len(missed), old_detected=len(sample)-len(prior))
    return dict(start=start, end_excluded=end, fields_by_torsion_size=ranks, widths=widths,
                by_width=totals, combinations=pairs, true_excess=6*len(sample),
                columns=["original","additional"], counts=counts)


def report():
    first = compare(2048,32768,[2,3,4])
    old = json.loads((root/"RankWindowCheck.json").read_text())["search"]
    ext = json.loads((root/"RankLiftCheck.json").read_text())["finite"]
    totals = first["by_width"]["2"]["totals"]
    assert totals["score"] == ext["all_scores"]
    assert totals["successes"] == ext["all_successes"]
    assert totals["lifted"] == ext["totals"]["extras"]
    assert first["true_excess"] == old["totals"]["true"] == 312
    assert first["combinations"]["3+4"]["detected"] == 52
    assert first["counts"]["-27156"] == [[24,0],[0,0],[176,0]]
    second = compare(32768,65536,[3,4])
    return dict(first=first, next_window=second)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    print(json.dumps(report(),sort_keys=True,indent=2))