# SPDX-License-Identifier: MIT
"""F4(K2,9) >= 45. Exhaustive, using Python 3.10+ only. See 10.md for the proof."""

from collections import Counter
from functools import lru_cache
from itertools import combinations, permutations
from math import comb, factorial, prod

if not __debug__:
    raise SystemExit("Do not use -O")


def subsets(n, k):
    return [sum(1 << i for i in b) for b in combinations(range(n), k)]


def indices(x):
    while x:
        b = x & -x
        yield b.bit_length() - 1
        x ^= b


def containing(b, family):
    return sum(1 << i for i, u in enumerate(family) if b & u == b)


def mask_union(x, arr):
    a = 0
    for i in indices(x):
        a |= arr[i]
    return a


def prove_eight():
    """For every set of f triples on 8 points, 2f + #unhit 4-sets >= 39."""
    # Split into a core of six and two labelled extra points. There is a choice
    # of core with at most floor(19 * C(6,3)/C(8,3))=6 triples, else f>=20.
    pairs, tri, quad = [subsets(6, k) for k in (2, 3, 4)]
    assert 19 * 20 // 56 == 6
    renames = []
    for p in permutations(range(6)):
        renames.append([1 << tri.index(sum(1 << p[i] for i in indices(t))) for t in tri])
    seen = set()
    reps = []
    for k in range(7):
        for A in subsets(20, k):
            if A in seen:
                continue
            seen.update(mask_union(A, p) for p in renames)
            reps.append(A)
    assert len(seen) == sum(comb(20, k) for k in range(7)) and len(reps) == 170
    # The mask i encodes any graph B on the core. missing[i] marks exactly
    # those triples in which B contains no edge.
    N = 1 << 15
    links = [containing(x, tri) for x in pairs]
    missing = [((1 << 20) - 1) ^ mask_union(i, links) for i in range(N)]
    stars = [list(indices(containing(1 << i, pairs))) for i in range(6)]
    touch = [containing(t, quad) for t in tri]
    # Pack one unsigned cost per byte in a large integer. Each cost stays
    # below 128: initially <= 30+20, transfer adds <=15, stars only reduce.
    unit = int.from_bytes(b"\x01" * N, "little")
    flag = unit << 7
    masks = [
        int.from_bytes((b"\xff" * (1 << j) + b"\x00" * (1 << j)) * (N >> (j + 1)), "little")
        for j in range(15)
    ]

    def minimum(x, y):
        # x + 128 - y has its high bit set exactly where x>=y, without borrowing.
        m = (((x | flag) - y) & flag) >> 7
        return x ^ ((x ^ y) & (m * 255))

    least = 40
    for A in reps:
        base = 2 * A.bit_count() + 15 - mask_union(A, touch).bit_count()
        g = bytes(2 * i.bit_count() + (z & ~A).bit_count() for i, z in enumerate(missing))
        # For each target edge set U, get min_C g(C)+|U minus C|.
        d = int.from_bytes(g, "little")
        for j, low in enumerate(masks):
            shift = 8 << j
            x = d & low
            y = (d >> shift) & low
            d = minimum(x, y) | ((minimum(x + (unit & low), y)) << shift)
        # Selecting {i,6,7} for cost 2 makes all edges incident to i free.
        for star in stars:
            z = d
            for j in star:
                z &= masks[j]
                z |= z << (8 << j)
            d = minimum(d, z + 2 * unit)
        # Reverse byte order to pair B with U=the complement of B.
        best = base + min(a + b for a, b in zip(g, d.to_bytes(N, "big")))
        least = min(best, least)
        assert best >= 39
    assert least == 39
    return len(reps)


# Candidate graphs P of ordinary pairs. Preserve every degree partition.
def partitions(s, n, cap):
    if s == 0:
        yield (0,) * n
    elif n > 0 and s <= n * cap:
        for d in range(min(s, cap), (s - 1) // n, -1):
            for rem in partitions(s - d, n - 1, d):
                yield (d,) + rem


def graphs(p):
    """A graph is represented by 9 adjacency masks; also count the labelings represented."""

    @lru_cache(None)
    def extend_row(i, need, free, forced, classes):
        result = []
        for subset in combinations(indices(free), need - forced.bit_count()):
            incident = forced | sum(1 << v for v in subset)
            factor = 1
            for group in classes:
                size = group.bit_count()
                take = (group & incident).bit_count()
                # Select only the first 'take' columns of this interchangeable class.
                block = group & incident
                if block and ((group ^ block) & ((1 << block.bit_length()) - 1)):
                    break
                factor *= comb(size, take)
            else:
                result.append((incident, factor))
        return result

    def step(i, rem, G, weight):
        if i == 8:
            if rem[i] == 0:
                assert tuple(x.bit_count() for x in G) == degrees
                yield tuple(G), weight
            return
        free = forced = 0
        classes = {}
        for j in range(i + 1, 9):
            if not 0 <= rem[j] <= 8 - i:
                return
            if rem[j] == 8 - i:
                forced |= 1 << j
            elif rem[j] > 0:
                free |= 1 << j
            key = (degrees[j], G[j])
            classes[key] = classes.get(key, 0) | (1 << j)
        if not forced.bit_count() <= rem[i] <= forced.bit_count() + free.bit_count():
            return
        groups = tuple(u for u in classes.values() if u.bit_count() > 1)
        for neighbors, w in extend_row(i, rem[i], free, forced, groups):
            H = G.copy()
            H[i] = G[i] | neighbors
            R = rem.copy()
            for j in indices(neighbors):
                H[j] |= 1 << i
                R[j] -= 1
            yield from step(i + 1, R, H, weight * w)

    for degrees in partitions(2 * p, 9, 8):
        w = factorial(9) // prod(factorial(k) for k in Counter(degrees).values())
        yield from step(0, list(degrees), [0] * 9, w)


pairs, tri, quad = [subsets(9, k) for k in (2, 3, 4)]
through = [containing(e, tri) for e in pairs]
above = [containing(t, quad) for t in tri]
below = [sum(1 << i for i, t in enumerate(tri) if t & b == t) for b in quad]
vertex = [containing(1 << j, tri) for j in range(9)]
without = [((1 << 126) - 1) ^ containing(1 << j, quad) for j in range(9)]


def holes_min(f):
    # Sum 2*f_8 + h_8 >=39 over nine single-vertex deletions.
    return max(0, (351 - 12 * f + 4) // 5)


def global_q(p):
    e = 36 - p
    d, r = divmod(2 * e, 9)
    return max(0, ((9 - r) * d * d + r * (d + 1) ** 2 - 9 * e + 11) // 12)


def required_q(T):
    # Each pair is in at most 2 triples per covering 4-set. Each 4-set has 6 pairs.
    return (sum(((T & w).bit_count() + 1) // 2 for w in through) + 5) // 6


def covering_capacity(T):
    K = sum(1 << i for i, w in enumerate(below) if w & T == w)
    # At most q-h nonholes in Q. Only their triples can cover an independent
    # 4-set outside the h holes. Overcount the union by adding sizes.
    sizes = sorted(((mask_union(w & T, above) & K).bit_count() for w in below), reverse=True)
    return K.bit_count(), sizes


def try_f(available_jobs, limits, f):
    # The clauses specify triples that can hit a required 4-set or uncovered pair.
    initial = sorted(set(available_jobs), key=lambda x: (x.bit_count(), x))

    def visit(selected, available, jobs):
        while True:
            left = f - selected.bit_count()
            if left < 0:
                return False
            for z, d in zip(vertex, limits):
                used = (z & selected).bit_count()
                if used > d:
                    return False
                if used == d:
                    available &= ~z
            unit = 0
            todo = []
            for clause in jobs:
                if selected & clause:
                    continue
                x = clause & available
                if not x:
                    return False
                if x.bit_count() == 1:
                    unit |= x
                todo.append(x)
            if not todo:
                return True
            if not left:
                return False
            jobs = todo
            if not unit:
                break
            selected |= unit
            available &= ~unit
        best = min(jobs, key=int.bit_count)
        for i in indices(best):
            available &= ~(1 << i)
            if visit(selected | (1 << i), available, jobs):
                return True
        return False

    return visit(0, (1 << 84) - 1, initial)


def exclude44():
    stats = Counter()

    def finish(Q, remaining):
        # This assertion matters. If any smaller Q had sufficed for the triangles,
        # we would also need to enumerate every completion up to the budget.
        assert remaining == 0 and Q.bit_count() == q
        stats["covers"] += 1
        for z in range(holes_min(f), q + 1):
            for subset in combinations(indices(Q), z):
                holes = sum(1 << j for j in subset)
                stats["choices"] += 1
                # On deleting v, 2*(f-deg(v))+h_8(v)>=39.
                limits = [f - (40 - (holes & w).bit_count()) // 2 for w in without]
                if sum(limits) < 3 * f:
                    continue
                forbidden = mask_union(holes, below)
                jobs = [a & ~forbidden for a in uncovered]
                jobs.extend(w & ~forbidden for j, w in enumerate(below) if not (holes >> j & 1))
                if 0 in jobs:
                    continue
                stats["residual"] += 1
                assert not try_f(jobs, limits, f)

    def recurse(T, left, Q, excluded):
        stats["nodes"] += 1
        if T == 0:
            finish(Q, left)
            return
        if required_q(T) > left:
            return
        i = min(indices(T), key=lambda i: (above[i] & ~excluded).bit_count())
        for j in order[i]:
            b = 1 << j
            if b & excluded:
                continue
            recurse(T & ~below[j], left - 1, Q | b, excluded)
            excluded |= b

    for p in range(37):
        candidates = [
            (f, 44 - p - f)
            for f in range(45 - p)
            if 44 - p - f >= max(holes_min(f), global_q(p))
        ]
        if not candidates:
            continue
        stats["pmax"] = max(stats["pmax"], p)
        mass = 0
        for P, weight in graphs(p):
            stats["graphs"] += 1
            mass += weight
            notP = sum(
                1 << i
                for i, (a, b) in enumerate(combinations(range(9), 2))
                if not (P[a] >> b & 1)
            )
            uncovered = [through[i] for i in indices(notP)]
            T = (1 << 84) - 1
            for i in range(36):
                if not (notP >> i & 1):
                    T &= ~through[i]
            low = required_q(T)
            if all(q < low for f, q in candidates):
                continue
            size, capacities = covering_capacity(T)
            for f, q in candidates:
                if q < low:
                    continue
                if not any(
                    size <= h + sum(capacities[: q - h]) for h in range(holes_min(f), q + 1)
                ):
                    continue
                stats["cases"] += 1
                order = {
                    i: sorted(
                        indices(above[i]),
                        key=lambda j: (below[j] & T).bit_count(),
                        reverse=True,
                    )
                    for i in indices(T)
                }
                recurse(T, q, 0, 0)
        assert mass == comb(36, p)
        stats["labelled"] += mass
    return dict(stats)


def verify_lower():
    n = prove_eight()
    stats = exclude44()
    print(f"   8-point bound: {n} cores, 2f+h >= 39. 9-point exclusion: {stats}", flush=True)
    assert stats == dict(
        pmax=13,
        graphs=61307,
        labelled=4552602248,
        cases=625,
        nodes=219695,
        covers=128,
        choices=40146,
        residual=24,
    )
    return stats


if __name__ == "__main__":
    verify_lower()
