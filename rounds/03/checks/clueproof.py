# SPDX-License-Identifier: MIT
"""Distinguishing positions for the labelled order-six magic figures. No solver needed."""

from collections import Counter, defaultdict
from itertools import combinations


def bits(x):
    while x:
        b = x & -x
        yield b.bit_length() - 1
        x ^= b


def extras(violations, k=3):
    """Minimum extra coordinates needed to hit every difference mask, up to k."""
    if not violations:
        return ()
    if not k:
        return None
    for i in bits(min(violations, key=int.bit_count)):
        a = extras([v for v in violations if not (v >> i & 1)], k - 1)
        if a is not None:
            return (i,) + a


def best(violations):
    for k in range(6):
        x = extras(violations, k)
        if x is not None:
            return x
    raise AssertionError()


def inspect(boards, meta=None):
    # Row order: decreasing a, then increasing b, c=11-a-b.
    V = [
        (a, b, 11 - a - b)
        for a in range(11, -1, -1)
        for b in range(12 - a)
        if not (a % 2 and b % 2)
    ]
    twins = [[i for i, v in enumerate(V) if v[j] == 10] for j in range(3)]
    base = [a for a, b in twins]
    other = [b for a, b in twins]

    def norm(w):
        a = bytearray(w)
        for i, j in twins:
            if a[i] > a[j]:
                a[i], a[j] = a[j], a[i]
        return bytes(a)

    assert len(boards) == 154656
    groups = defaultdict(list)
    for w in sorted(boards):
        groups[bytes(w[i] for i in base)].append(w)
    damage = set()
    n = 0
    stats = Counter()
    personal = {}
    witness = {}
    adaptive = Counter()
    for g in groups.values():
        diffs = [[] for w in g]
        whole = []
        for i, j in combinations(range(len(g)), 2):
            x, y = g[i], g[j]
            m = sum(1 << k for k in range(63) if x[k] != y[k])
            assert m
            n += 1
            damage.add(m)
            diffs[i].append(m)
            diffs[j].append(m)
            whole.append(m)
        v = best(whole)
        stats[len(v)] += 1
        if len(v) <= 1:
            adaptive[len(v)] += 1
        else:
            # Choose a fourth clue which splits into buckets each distinguishable
            # by one (bucket-dependent) fifth clue.
            for i in range(63):
                parts = defaultdict(list)
                for w in g:
                    parts[w[i]].append(w)
                if all(
                    len(a) == 1 or any(len({w[j] for w in a}) == len(a) for j in range(63))
                    for a in parts.values()
                ):
                    adaptive[2] += 1
                    break
            else:
                raise AssertionError("depth 5 failed")
        for w, d in zip(g, diffs):
            a = norm(w)
            z = best(d)
            if len(z) < personal.get(a, 100):
                personal[a] = len(z)
                witness[a] = [list(w), base + list(z)]
    attainable = Counter(3 + m for m in personal.values())
    assert len(personal) * 8 == len(boards)
    minimal = []
    for pattern in sorted(damage, key=int.bit_count):
        if not any(not (x & ~pattern) for x in minimal):
            minimal.append(pattern)
    choices = [i for i in range(63) if i not in base]
    skipped = {
        i: sum(1 << j for j, u in enumerate(minimal) if not (u >> i & 1)) for i in choices
    }
    opt = Counter()

    def count(start, left, live, both):
        if left == 0:
            if not live:
                opt[both] += 1
            return
        for j in range(start, len(choices) - left + 1):
            i = choices[j]
            count(j + 1, left - 1, live & skipped[i], both + (i in other))

    for r in range(6):
        count(0, r, (1 << len(minimal)) - 1, 0)
        if opt:
            break
    fixed = base + [14, 15, 38, 26, 34]
    assert len({bytes(w[i] for i in fixed) for w in boards}) == len(boards)
    rec = dict(
        corner_indices=twins,
        fixed=fixed,
        positions=[V[j] for j in fixed],
        collisions=n,
        types=len(damage),
        minimal=len(minimal),
        extra_needed=r,
        with_both=dict(opt),
        arrangements=sum(t * (1 << (3 - j)) for j, t in opt.items()),
        bucket_extra=dict(stats),
        adaptive_extra=dict(adaptive),
        worst_bucket=max(len(g) for g in groups.values()),
        personal={k: x * 8 for k, x in attainable.items()},
        examples={
            k + 3: witness[min(v for v in personal if personal[v] == k)]
            for k in set(personal.values())
        },
    )
    assert rec["extra_needed"] == 5 and rec["arrangements"] == 52080
    assert rec["personal"] == {3: 108000, 4: 45792, 5: 864}
    assert rec["adaptive_extra"] == {0: 52536, 1: 35550, 2: 1530}
    if meta:
        import json

        assert json.loads(json.dumps(rec)) == meta
    return rec
