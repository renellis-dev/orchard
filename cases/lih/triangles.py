# SPDX-License-Identifier: MIT
"""Optional last-step check of the eight-vertex graphs in hand-proof.md.

Everything up to the two possible graph shapes is a hypothesis of this
script. Neither the Pauli input nor the full lower-bound argument is tested
here. Vertex numbers agree with assets/overlap.svg.
"""

from itertools import combinations, permutations


def complete(vertices):
    return {frozenset(pair) for pair in combinations(vertices, 2)}


VERTICES = tuple(range(1, 9))
ALL = complete(VERTICES)
SIX = (complete(range(1, 7)) - {frozenset((i, i + 1)) for i in (1, 3, 5)}) | complete((7, 8))
FIVE = (
    (complete(range(1, 6)) - complete((1, 2, 3)))
    | complete((6, 7, 8))
    | {frozenset((i, i + 5)) for i in (1, 2, 3)}
)


def counts(graph):
    triangles = [complete(v) for v in combinations(VERTICES, 3) if complete(v) <= graph]
    return len(triangles), max(sum(e in triangle for triangle in triangles) for e in graph)


def test_pair(left, right):
    # Try every alignment of the two projections. One common edge suffices.
    edges = [tuple(e) for e in left]
    blocked = 0
    for perm in permutations(VERTICES):
        if not any(frozenset((perm[i - 1], perm[j - 1])) in right for i, j in edges):
            raise ValueError(f"Disjoint alignment: {perm}")
        blocked += 1
    return blocked


if __name__ == "__main__":
    for split, graph, expected in [
        ("6+2", SIX, ((8, 2), (6, 2))),
        ("5+3", FIVE, ((4, 3), (4, 2))),
    ]:
        observed = (counts(graph), counts(ALL - graph))
        if observed != expected:
            raise ValueError((split, observed))
        print(
            split, "(triangles, maximum through one edge) for graph and complement:", observed
        )
    total = sum(test_pair(a, b) for a in (SIX, FIVE) for b in (SIX, FIVE))
    if total != 4 * 40320:
        raise ValueError("Incomplete search")
    print(f"All {total:,} alignments have an edge in common.")
