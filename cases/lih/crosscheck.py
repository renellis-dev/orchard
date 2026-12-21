# SPDX-License-Identifier: MIT
"""Second LiH certificate audit. Pure stdlib, independent of verify.py.

Forward generator products, K4 in a graph of unlabeled slices, no anchoring
of either alphabet in the projection count, and a direct packing test.
"""

from __future__ import annotations

import hashlib
import json
from collections import Counter, defaultdict
from itertools import combinations, combinations_with_replacement, permutations, product
from pathlib import Path

RAW = Path(__file__).resolve().parent
ABCD = range(4)
PAIRS = tuple(combinations(ABCD, 2))
SITES = (0, 1, 2, 5, 3)
INPUT = "86da70308552850a56045fdae64003b3760980d8b365056306802e18f9999d6f"


def check(test):
    if not test:
        raise ArithmeticError("independent verification failed")


def read(name):
    return (RAW / name).read_bytes()


def pauli(word):
    check(len(word) == 12 and not set(word) - set("IXYZ"))
    return (
        sum(1 << k for k, c in enumerate(word) if c in "XY"),
        sum(1 << k for k, c in enumerate(word) if c in "YZ"),
    )


def anti(left, right):
    return ((left[0] & right[1]) ^ (left[1] & right[0])).bit_count() % 2


def generator_product(support):
    # Build the word forward, ignoring phase. A generator has one X or Y
    # and a Z on each earlier wire. Products add binary masks by XOR.
    x = z = 0
    for port, symbol in support:
        wire = 2 * SITES[symbol] + port // 2
        x ^= 1 << wire
        z ^= (1 << wire) - 1
        if port % 2:
            z ^= 1 << wire
    return x, z


def projection_data():
    maps = list(permutations(ABCD))
    images = {}
    for p in maps:
        images[frozenset(enumerate(p))] = frozenset(
            (ab, tuple(sorted(p[j] for j in ab))) for ab in PAIRS
        )
    halves = defaultdict(set)
    for a, b in product(PAIRS, repeat=2):
        loc = frozenset((i, j) for i, j in product(ABCD, repeat=2) if (i in a) == (j in b))
        halves[loc].add((a, b))
    check(len(halves) == 18 and all(len(s) == 2 for s in halves.values()))
    return images, halves


def subgraph(real_words):
    # Encode symbols across four ports. No lookup by the original inverse map.
    core = {v: generator_product(enumerate(v)) for v in product(ABCD, repeat=4)}
    singles = {}
    doubles = {}
    for a, b in PAIRS:
        singles[a, b] = {
            (u, v): generator_product(
                [(a, u), (b, v)] + [(j, 4) for j in ABCD if j not in (a, b)]
            )
            for u, v in product(ABCD, repeat=2)
        }
        if (a, b) in ((0, 1), (2, 3)):
            doubles[a, b] = {
                (x, y): generator_product([(a, j) for j in x] + [(b, j) for j in y])
                for x, y in product(PAIRS, repeat=2)
            }
    whole = (
        set(core.values())
        | {v for q in singles.values() for v in q.values()}
        | {v for q in doubles.values() for v in q.values()}
    )
    check(len(whole) == 424 and whole <= real_words)
    # All core conflicts are exactly triples differing in an odd number
    # of positions across the four symbols.
    for a, b in combinations(core, 2):
        check(anti(core[a], core[b]) == sum(i == j for i, j in zip(a, b)) % 2)
    return core, singles, doubles


def sliced_cliques():
    triples = tuple(product(ABCD, repeat=3))

    def common(a, b):
        return sum(x == y for x, y in zip(a, b))

    # Same first letter: two different compatible triples share exactly
    # one position. Different first letters require zero or two shared.
    inside = [{j for j, b in enumerate(triples) if common(a, b) == 1} for a in triples]
    across = [{j for j, b in enumerate(triples) if common(a, b) % 2 == 0} for a in triples]
    runs = []
    supported = []
    for a, b, c, d in combinations(range(64), 4):
        if b not in inside[a] or c not in inside[a] or c not in inside[b]:
            continue
        match = inside[a] & inside[b] & inside[c]
        if d not in match:
            continue
        check(not match & inside[d])  # every possible fifth point excluded
        runs.append(frozenset((a, b, c, d)))
        supported.append(across[a] & across[b] & across[c] & across[d])
    check(len(runs) == 720 and len(set(runs)) == 720)
    # Runs cannot repeat across slices. Order is restored only after
    # enumerating every unlabeled 4-clique.
    higher = [
        {j for j in range(i + 1, len(runs)) if runs[j] <= supported[i]}
        for i in range(len(runs))
    ]
    for i, nexts in enumerate(higher):
        for j in sorted(nexts):
            common_ij = nexts & higher[j]
            for k in sorted(common_ij):
                for m in sorted(common_ij & higher[k]):
                    yield tuple(
                        tuple(triples[r] for r in sorted(runs[t])) for t in (i, j, k, m)
                    )


def check_classification(core, singles, doubles, images, halves):
    # Test which individual auxiliary vertices really commute with the
    # selected core words. No joint auxiliary compatibility is assumed.
    admissible = {}
    for pair, projections in [("s", singles), ("d", doubles)]:
        for pos, vertices in projections.items():
            for x, w in vertices.items():
                admissible[pair, pos, x] = {r for r, q in core.items() if not anti(w, q)}
    stats = Counter()
    unlabeled = 0
    for clique in sliced_cliques():
        unlabeled += 1
        for assignment in permutations(clique):
            points = {(j, *v) for j, run in enumerate(assignment) for v in run}
            check(len(points) == 16)
            buckets = []
            for a, b in PAIRS:
                count = Counter((r[a], r[b]) for r in points)
                cells = frozenset(count)
                can_use = {x for x in singles[a, b] if points <= admissible["s", (a, b), x]}
                if cells in images:
                    check(can_use == cells and set(count.values()) == {4})
                    cover = images[cells]
                    buckets.append("P")
                elif cells in halves:
                    check(not can_use and set(count.values()) == {2})
                    cover = halves[cells]
                    buckets.append("H")
                else:
                    check(not can_use and set(count.values()) == {1})
                    cover = set()
                    buckets.append("U")
                if (a, b) in doubles:
                    can_pair = {
                        x for x in doubles[a, b] if points <= admissible["d", (a, b), x]
                    }
                    check(can_pair == cover)
            stats["".join(buckets)] += 1
    # Coordinate pair order AB, AC, AD, BC, BD, CD differs from verify.py.
    check(stats == {"PUUUUP": 576, "UPUUPU": 576, "UUPPUU": 576, "HHHHHH": 2592})
    return unlabeled, dict(stats)


def eligible(images, halves, k, t):
    # Do not select an identity and do not relabel. Enumerate H multisets,
    # then use the forced counts in row zero to enumerate P maps by buckets.
    # Base-16 digits store 16 exact cell multiplicities (each <= 8).
    weight = {(i, j): 16 ** (4 * i + j) for i, j in product(ABCD, repeat=2)}
    matrix = {p: sum(weight[z] for z in p) for p in images}
    buckets = [[p for p in images if (0, v) in p] for v in ABCD]
    sets = set()
    counters = Counter()
    for hs in combinations_with_replacement(list(halves), t):
        counters["H_multisets"] += 1
        residual = {z: k + t - 2 * sum(z in h for h in hs) for z in weight}
        if not all(x >= 4 and x % 4 == 0 for x in residual.values()):
            continue
        counters["H_after_occupancy"] += 1
        target = sum(weight[z] * (x // 4) for z, x in residual.items())
        blocks = [combinations_with_replacement(buckets[j], residual[0, j] // 4) for j in ABCD]
        half_coverage = set().union(*(halves[h] for h in hs))
        for selection in product(*blocks):
            counters["P_multisets_tried"] += 1
            maps = tuple(x for block in selection for x in block)
            check(len(maps) == k)
            if sum(matrix[p] for p in maps) != target:
                continue
            counters["P_exact_cells"] += 1
            if len(half_coverage.union(*(images[x] for x in maps))) == 36:
                sets.add(maps)
    identity = frozenset((i, i) for i in ABCD)
    counters.update(
        unanchored_sets=len(sets),
        identity_present=sum(identity in s for s in sets),
        repeated_maps=sum(len(set(x)) < len(x) for x in sets),
    )
    return sets, dict(counters)


def overlap_graph(group):
    return tuple(
        frozenset(j for j, q in enumerate(group) if j != i and p & q)
        for i, p in enumerate(group)
    )


def complement(graph):
    vertices = frozenset(range(len(graph)))
    return tuple(vertices - {i} - nbrs for i, nbrs in enumerate(graph))


def invariants(graph):
    # A triangle is counted on each of its three edges. Both the triangle
    # count and the most triangles through an edge are subgraph-monotone.
    common = [len(graph[i] & graph[j]) for i in range(len(graph)) for j in graph[i] if i < j]
    check(sum(common) % 3 == 0)
    return sum(common) // 3, max(common, default=0)


def can_pair(g, h):
    # Try a full bijection, not a common identity. Each edge of g must
    # map to a nonedge of h. Degree constraints are not needed for soundness.
    order = sorted(range(len(g)), key=lambda i: -len(g[i]))
    image = {}

    def search(candidates):
        if not candidates:
            return True
        u = order[len(image)]
        for v in candidates:
            if any(image[r] in h[v] for r in g[u] if r in image):
                continue
            image[u] = v
            if search(candidates - {v}):
                return True
            del image[u]
        return False

    return search(set(order))


def impossibility(images, halves):
    # α(core) <= 16, so 16 colors force 16 full groups and an exact
    # partition. Let k,l,m count the three product types and t the half type.
    options = set()
    for k, l, m in product(range(4, 17), repeat=3):
        t = 16 - k - l - m
        if (
            t >= 0
            and k + t >= 4
            and all(n % 2 == t % 2 for n in (k, l, m))
            and 6 * k + 2 * t >= 36
        ):
            options.add((k, t))
    rows = []
    for k, t in sorted(options):
        maps, stats = eligible(images, halves, k, t)
        distinct = {overlap_graph(x) for x in maps}
        witnesses = Counter(
            (invariants(g), invariants(complement(g))) for g in map(overlap_graph, maps)
        )
        stats["triangle_obstructions"] = [
            {"T_M": a, "complement_T_M": b, "multisets": n}
            for (a, b), n in sorted(witnesses.items())
        ]
        for ((T, M), _), (_, (T2, M2)) in product(witnesses, repeat=2):
            check(T > T2 or M > M2)
        # Deduplication removes only graphs with identical labeled edge sets.
        stats.update(
            k=k,
            t=t,
            labeled_overlap_graphs=len(distinct),
            ordered_graph_pairs=len(distinct) ** 2,
        )
        check(not any(can_pair(g, h) for g, h in product(distinct, repeat=2)))
        stats["packable_pairs"] = 0
        rows.append(stats)
    check(options == {(6, 0), (6, 2), (8, 0)})
    return rows


def mul(a, b):
    return tuple(tuple(sum(x * y for x, y in zip(row, col)) for col in zip(*b)) for row in a)


def adj(a):
    return tuple(tuple(x.conjugate() for x in row) for row in zip(*a))


def tensor(a, b):
    return tuple(tuple(x * y for x in row for y in line) for row in a for line in b)


def scale(t, a):
    return tuple(tuple(t * x for x in row) for row in a)


def derive_tables():
    single = {
        "I": ((1, 0), (0, 1)),
        "X": ((0, 1), (1, 0)),
        "Y": ((0, -1j), (1j, 0)),
        "Z": ((1, 0), (0, -1)),
    }
    double = {a + b: tensor(single[a], single[b]) for a, b in product(single, repeat=2)}
    H = ((1, 1), (1, -1))
    S = ((1, 0), (0, 1j))
    CX = ((1, 0, 0, 0), (0, 1, 0, 0), (0, 0, 0, 1), (0, 0, 1, 0))
    tabs = {}
    for name, gate, norm, words in [
        ("H", H, 2, single),
        ("S", S, 1, single),
        ("CX", CX, 1, double),
    ]:
        # No square root for H: compare H' P H' with +2Q or -2Q.
        inv = {scale(sign * norm, v): (sign, w) for sign in (1, -1) for w, v in words.items()}
        tabs[name] = {w: inv[mul(mul(gate, v), adj(gate))] for w, v in words.items()}
    return tabs


def check_files(source):
    data = json.loads(read("settings.json"))
    tables = derive_tables()
    results = {}
    for name, n in [("group17.txt", 17), ("reference17.txt", 17), ("published18.txt", 18)]:
        lines = [row.split() for row in read(name).decode("ascii").splitlines()]
        check(len(lines) == len(data[name]) == n and all(lines))
        check(Counter(w for line in lines for w in line) == Counter(list(source)))
        certified = 0
        not_qwc = 0
        gates = Counter()
        for line, setting in zip(lines, data[name]):
            not_qwc += int(
                any(
                    any(u != v and u != "I" and v != "I" for u, v in zip(a, b))
                    for a, b in combinations(line, 2)
                )
            )
            check(not any(anti(pauli(a), pauli(b)) for a, b in combinations(line, 2)))
            check(len(line) == len(setting["z"]))
            for g, *wire in setting["gates"]:
                check(len(set(wire)) == len(wire) == 1 + int(g == "CX"))
                gates[g] += 1
            for word, target in zip(line, setting["z"]):
                signs = 1
                layer = list(word)
                for tag, *idx in setting["gates"]:
                    sign, result = tables[tag]["".join(layer[q] for q in idx)]
                    signs *= sign
                    for q, c in zip(idx, result):
                        layer[q] = c
                check(set(layer) <= set("IZ"))
                check(("+" if signs == 1 else "-") + "".join(layer) == target)
                certified += 1
        results[name] = {
            "groups": n,
            "diagonalized": certified,
            "groups_not_qubitwise_commuting": not_qwc,
            "gate_tally": dict(gates),
        }
    return results


def main():
    inputs = [
        "verify.py",
        "lih_jw.json",
        "settings.json",
        "group17.txt",
        "reference17.txt",
        "published18.txt",
    ]
    hashes = {f: hashlib.sha256(read(f)).hexdigest() for f in inputs}
    check(hashes["lih_jw.json"] == INPUT)
    source = json.loads(read("lih_jw.json"))
    words = set(map(pauli, source))
    check(len(words) == len(source) == 630)
    check(all(a or b for a, b in words))
    conflicts = sum(anti(a, b) for a, b in combinations(words, 2))
    check(conflicts == 76272)
    certificate = check_files(source)
    core, single, double = subgraph(words)
    images, halves = projection_data()
    n, counts = check_classification(core, single, double, images, halves)
    print("unordered cliques", n, "ordered maximal types", counts, flush=True)
    counts2 = impossibility(images, halves)
    result = {
        "files_sha256": hashes,
        "anticommuting_pairs": conflicts,
        "upper_and_cliffords": certificate,
        "unlabeled_slice_cliques": n,
        "coordinate_order": "AB AC AD BC BD CD",
        "full_types": counts,
        "cases": counts2,
        "result": "No 16-color partition of the 424-word witness; FC minimum for this support = 17.",
    }
    print(counts2, flush=True)
    print(result["result"])


if __name__ == "__main__":
    main()
