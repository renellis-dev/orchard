# SPDX-License-Identifier: MIT
"""Check the known order-ten classification by a second counting route.

Fix the neighbours of vertex 0 to 1,2,3. Generate the full set of simple
cubic graphs, the set of unions of three disjoint perfect matchings,
and the two exceptional isomorphism classes separately. Compare sets.
The counts are a check of Lepiarz 2612.02049v1 §4, not a novelty claim.
"""

from itertools import combinations, permutations
from math import comb

PETERSEN = [(i, (i+1) % 5) for i in range(5)] + [
    (i+5, (i+2) % 5+5) for i in range(5)] + [(i, i+5) for i in range(5)]
HALF = [(a, b) for a, b in combinations(range(4), 2) if (a, b) != (2, 3)]
HALF.extend([(2, 4), (3, 4)])
BRIDGE = HALF + [(a+5, b+5) for a, b in HALF] + [(4, 9)]
BIT = [[1 << (10*min(i, j)+max(i, j)) for j in range(10)] for i in range(10)]


def cubic(n):
    need = [0, 2, 2, 2] + [3]*(n-4)

    def visit(i, mask):
        while i < n and need[i] == 0:
            i += 1
        if i == n:
            yield mask
            return
        later = [j for j in range(i+1, n) if need[j]]
        for subset in combinations(later, need[i]):
            new = mask
            for j in subset:
                need[j] -= 1
                new |= BIT[i][j]
            yield from visit(i+1, new)
            for j in subset:
                need[j] += 1

    return set(visit(1, BIT[0][1] | BIT[0][2] | BIT[0][3]))


def matchings(vertices):
    if not vertices:
        yield 0
        return
    u = vertices[0]
    for k, v in enumerate(vertices[1:], 1):
        for rem in matchings(vertices[1:k]+vertices[k+1:]):
            yield rem | BIT[u][v]


def three_colors(n):
    by_neighbor = [[BIT[0][a] | m for m in matchings([i for i in range(1, n) if i != a])]
                   for a in (1, 2, 3)]
    return {a | b | c for a in by_neighbor[0] for b in by_neighbor[1] if not (a & b)
            for c in by_neighbor[2] if not ((a | b) & c)}


def copies(model):
    found = set()
    for v in range(10):
        neighbors = {b if a == v else a for a, b in model if a == v or b == v}
        others = set(range(10)) - {v} - neighbors
        for first in permutations(neighbors):
            for rest in permutations(others):
                rename = dict(zip((v,)+first+rest, range(10), strict=True))
                mask = sum(BIT[rename[a]][rename[b]] for a, b in model)
                found.add(mask)
    return found


def main():
    print("order   all labelled   fixed neighbors   3-colorable   Petersen   bridge")
    for n in (4, 6, 8, 10):
        full = cubic(n)
        colorable = three_colors(n)
        p = copies(PETERSEN) if n == 10 else set()
        b = copies(BRIDGE) if n == 10 else set()
        if full != colorable | p | b or len(full) != len(colorable)+len(p)+len(b):
            raise ValueError("classification failed")
        counts = (len(full), len(colorable), len(p), len(b))
        expected = {4: (1, 1, 0, 0), 6: (7, 7, 0, 0), 8: (553, 553, 0, 0),
                    10: (133105, 131395, 360, 1350)}
        if counts != expected[n]:
            raise ValueError("different labelled counts")
        print(f"{n:5} {len(full)*comb(n-1, 3):14,} {len(full):17,} "
              f"{len(colorable):13,} {len(p):10,} {len(b):8,}")


if __name__ == "__main__":
    main()
