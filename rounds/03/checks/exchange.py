# SPDX-License-Identifier: MIT
"""Local improvement needs r+1 outside points passing the old-pair obstruction after r deletions."""

import itertools
import json
from pathlib import Path


def pairs(S):
    S = list(map(tuple, S))
    inside = set(S)
    B = {p: set() for p in itertools.product(range(7), repeat=3) if p not in inside}
    from math import gcd

    for i, j in itertools.combinations(range(74), 2):
        step = [y - x for x, y in zip(S[i], S[j])]
        g = gcd(*step)
        for k in range(-6, 7):
            if k in (0, g):
                continue
            p = tuple(a + k * (b // g) for a, b in zip(S[i], step))
            if p in B:
                B[p].add((1 << i) | (1 << j))
    return B


def run(S, r):
    buckets = pairs(S)
    K = sorted((tuple(sorted(e)), p) for p, e in buckets.items() if len(e) <= r)
    K.sort(key=lambda t: len(t[0]))
    visit = [0] * (r + 1)
    hits = set()

    def check(D, lo, live, enabled):
        free = r - D.bit_count()
        visit[free] += 1
        if len(live) + enabled <= r:
            return
        if enabled > r:
            hits.add(D)
            return
        for ix, (idx, ps) in enumerate(live):
            if enabled + len(live) - ix <= r:
                break
            if len(ps) > free:
                continue
            masks = [D]
            for p in ps:
                a = p & -p
                b = p - a
                masks = [x | y for x in masks for y in (a, b)]
            for t in masks:
                now = enabled + 1
                rem = free - len(ps)
                keep = []
                for j, pairs0 in live[ix + 1 :]:
                    if len(pairs0) > free:
                        continue
                    w = [p for p in pairs0 if not p & t]
                    if not w:
                        now += 1
                    elif len(w) <= rem:
                        keep.append((j, w))
                if len(keep) + now > r:
                    check(t, idx + 1, keep, now)

    check(0, 0, [(i, ps) for i, (ps, p) in enumerate(K)], 0)
    return visit, sorted(hits)


if __name__ == "__main__":
    S = json.loads(
        (Path(__file__).resolve().parents[1] / "evidence" / "08.json").read_text(
            encoding="utf8"
        )
    )["base"]
    for r in range(1, 9):
        print(r, run(S, r), flush=True)
