# SPDX-License-Identifier: MIT
"""P010. A primal witness and a clique cover fix the optimum. Count ties row by row."""

import json
from collections import defaultdict
from itertools import combinations
from pathlib import Path


def main():
    if not __debug__:
        raise RuntimeError("Remove -O")
    d = json.loads(
        (Path(__file__).resolve().parents[1] / "data/kings.json").read_text(encoding="utf8")
    )
    nodes = {(i, j) for i, row in enumerate(d["rows"]) for j in row}

    def attack(a, b):
        return max(abs(a[0] - b[0]), abs(a[1] - b[1])) == 1

    assert len(nodes) == 100 and sum(attack(a, b) for a, b in combinations(nodes, 2)) == 236
    selected = set(map(tuple, d["selected"]))
    assert len(selected) == 35 and selected <= nodes
    assert not any(attack(a, b) for a, b in combinations(selected, 2))
    assert len(d["squares"]) == 35
    assert nodes <= {
        (i + r, j + c) for i, j in d["squares"] for r in range(2) for c in range(2)
    }
    # For each last row keep the largest prefix size and its multiplicity.
    prior = {0: (0, 1)}
    for row in d["rows"]:
        legal = sum(1 << i for i in row)
        current = {}
        mask = legal
        while True:
            if not mask & (mask << 1):
                banned = mask | mask << 1 | mask >> 1
                scores = defaultdict(int)
                for prev, (size, n) in prior.items():
                    if not prev & banned:
                        scores[size + mask.bit_count()] += n
                best = max(scores)
                current[mask] = (best, scores[best])
            if mask == 0:
                break
            mask = (mask - 1) & legal
        prior = current
    optimum = max(size for size, n in prior.values())
    count = sum(n for size, n in prior.values() if size == optimum)
    assert (optimum, count) == (35, 1064)
    print(
        "P010  Figure 3A. 100 vertices, 236 edges, independence number 35, exactly 1064 largest sets."
    )


if __name__ == "__main__":
    main()
