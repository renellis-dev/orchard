# SPDX-License-Identifier: MIT
"""Orchard 2026-12-28 • standalone verifier. Python 3.10+; no internet, solver or PDF needed."""

import csv
import hashlib
import json
import re
import subprocess
import sys
import time
from collections import Counter, defaultdict
from itertools import combinations, permutations, product
from math import comb, gcd, isqrt, sqrt
from pathlib import Path
from statistics import mean, pstdev

if not __debug__:
    raise SystemExit("Do not use -O")
D = Path(__file__).resolve().parent
E = D / "evidence"
# The repository runner uses -I -S. Import only the fixed local checker directory.
sys.path.insert(0, str(D / "checks"))


def load(k):
    return json.loads((E / f"{k}.json").read_text(encoding="utf8"))


def audit_ledger():
    """Reconcile local listing IDs, case numbers and the reported search counts."""
    src = load("sources")
    occurrences = Counter()
    for page in src["title_lists"]:
        ids = page["ids"]
        assert ids == sorted(set(ids)) and len(ids) == page["title_rows"]
        assert all(re.fullmatch(r"2612\.\d{5}", i) for i in ids)
        occurrences.update(ids)
    assert len({row["url"] for row in src["title_lists"]}) == len(src["title_lists"]) == 6
    assert (
        sum(occurrences.values()) == 4677
        and len(occurrences) == src["unique_title_ids"] == 4415
    )
    assert Counter(occurrences.values()) == {1: 4155, 2: 258, 3: 2}

    primary = [i for i in src["sources"] if i["role"] == "primary"]
    assert [i["case"] for i in primary] == list(range(1, 11))
    assert len({i["version"].partition("v")[0] for i in primary}) == 10
    assert [i["case"] for i in primary if i["version"].partition("v")[0] in occurrences] == [
        5,
        8,
        9,
    ]
    assert all(re.fullmatch("[0-9a-f]{64}", s["sha256"]) for s in src["sources"])
    with (E / "attempts.csv").open(encoding="utf-8-sig", newline="") as stream:
        header, *rows = csv.reader(stream)
    for item, row in zip(primary, rows, strict=True):
        n = item["case"]
        assert len(row) == len(header) == 18
        assert row[0] == f"R3-{n:02d}" and row[2] == item["title"]
        assert row[4:6] == [item["version"], item["link"]]
        assert row[12] == f"notes/{n:02d}.zh-CN.md"
        assert row[14] == f"python -B rounds/03/verify.py {n}"
        for rel in row[12:14]:
            path = (D / rel).resolve()
            assert path.is_relative_to(D) and path.is_file()
    batches = load("queries")
    assert [v["batch"] for v in batches] == list(range(1, 70))
    assert sum(len(v["queries"]) for v in batches) == 79
    assert sum(len(v["url_sample"]) for v in batches) == 114
    print(
        "Search ledger: 4677 rows, 4415 IDs, 10 primary papers, 3 in the listings.", flush=True
    )


def one():
    s = load("01")
    A, B = s["printed"]
    assert len(A) == len(set(A)) == 33 and sorted(A) == sorted(B)

    def cost(a, b):
        return sum(x != y for x, y in zip(a, b, strict=True))

    def length(u):
        return sum(cost(a, b) for a, b in zip(u, u[1:]))

    assert list(map(length, [A, B])) == [98, 185]
    universe = ["".join(u) for u in product("012", repeat=6)]
    K = list(combinations(range(6), 3))

    def encode(u):
        return sum(1 << (j * 27 + int(u[x] + u[y] + u[z], 3)) for j, (x, y, z) in enumerate(K))

    Q = {a: encode(a) for a in universe}

    def union(l):
        q = 0
        for u in l:
            q |= Q[u]
        return q

    F = (1 << 540) - 1
    gap = F ^ union(A)
    assert gap.bit_count() == 17
    assert gap == sum(
        1 << (27 * K.index(tuple(int(x) - 1 for x in c)) + int(w, 3)) for c, w in s["missing"]
    )
    assert all(Q[x] & gap != gap for x in Q)
    # Any successful replacement of two rows must first cover the whole gap.
    pairs = [(x, y) for x, y in combinations(set(Q) - set(A), 2) if gap & (Q[x] | Q[y]) == gap]
    fixes = [
        (frozenset((u, v)), frozenset((x, y)))
        for u, v in combinations(A, 2)
        for x, y in pairs
        if union((set(A) - {u, v}) | {x, y}) == F
    ]
    assert fixes == [({"101102", "010100"}, {"121200", "201102"})]
    C = set(A) - fixes[0][0] | fixes[0][1]
    for key, rows, target in [("raw", set(A), [95, 192]), ("repaired", C, [100, 190])]:
        assert (
            all(sorted(p) == sorted(rows) for p in s[key])
            and list(map(length, s[key])) == target
        )
        assert max(cost(x, y) for x, y in combinations(rows, 2)) == 6
    flat = {a * 6 for a in "012"}
    p = {a: (5 if a in flat else 1 if a in fixes[0][0] else 3) for a in A}
    p["*"] = -5
    # Close an open path with a dummy vertex. Prices are in half-units.
    shortfalls = [
        (x, y, p[x] + p[y] - (0 if "*" in [x, y] else 2 * cost(x, y)))
        for x, y in combinations(p, 2)
    ]
    assert [(set([x, y]), z) for x, y, z in shortfalls if z > 0] == [({"000000", "010100"}, 2)]
    assert sum(p.values()) - 1 == 95
    assert all(cost(a, b) >= 3 for a, b in combinations(C, 2))
    assert all(cost(a, b) == 4 for a in flat for b in C - flat)
    # Three flat vertices are isolated at cost 3. At the opposite end a crossing is necessary.
    assert all(cost(a, b) == 6 for a, b in combinations(flat, 2))
    assert 32 * 3 + (6 - 2) == 100 and 32 * 6 - 2 == 190
    return "523/540, unique two-row repair, [95,192] -> [100,190]"


def two():
    from functools import lru_cache

    s = load("02")
    control = load("02-control")
    stadium = "SS SK LT KA DS DS HH NX".split()
    km = [
        [int(x) for x in line.split()]
        for line in [
            "0 2990 1067 2200 2792 1474 2982",
            "2986 0 4048 3153 546 1785 309",
            "1057 4049 0 2549 3796 2531 4041",
            "2156 3095 2539 0 2942 1747 3086",
            "2788 531 3851 2905 0 1626 232",
            "1473 1819 2536 1754 1749 0 1812",
            "3019 294 4081 3127 223 1848 0",
        ]
    ]
    tm = [
        [int(x) for x in line.split()]
        for line in [
            "0 239 105 222 215 139 242",
            "233 0 310 234 77 161 49",
            "113 325 0 208 307 221 336",
            "227 255 206 0 239 149 271",
            "211 74 288 230 0 148 39",
            "129 180 209 151 161 0 189",
            "231 47 311 229 38 162 0",
        ]
    ]
    assert s["teams"] == "SS SK LT KA DS LG HH NX".split()
    L = [list(dict.fromkeys(stadium)).index(h) for h in stadium]
    assert s["matrix"] == [[km[i][j] for j in L] for i in L] and tm == s["m7"]
    assert all(
        s[key] == control[key] for key in ["matrix", "teams", "league", "paper", "reported"]
    )
    assert s["t5"] == [7484, 5881, 7594, 7007, 5692, 4764, 6154, 5645] and s["t7"] == [
        6103,
        6071,
        6233,
        6139,
        5986,
        5852,
        6064,
        6074,
    ]
    assert s["reported"] == [
        [90869, 67147, 92049, 83111, 67950, 55380, 70170, 65524],
        [71856, 71635, 72527, 72058, 69800, 68663, 68985, 71834],
    ]
    assert sum(tm[3][j] for j in L) == 1586 and sum(tm[i][0] for i in L) == 1355

    def nearest_min(x):
        return (x + 4) // 8

    assert [
        nearest_min(sum(tm[i][j] - 10 * ((i, j) == (3, 0)) for j in L)) for i in range(7)
    ] == [172, 143, 227, 197, 124, 148, 132]
    assert [
        nearest_min(sum(tm[i][j] - 10 * ((i, j) == (3, 0)) for i in L)) for j in range(7)
    ] == [168, 149, 215, 188, 130, 141, 146]
    teams = s["teams"]
    cal = [(1, "六日", 2)] + [
        (w, o, 3)
        for w in range(2, 23)
        for o in ("二至四", "五至日")
        if (w, o) != (16, "五至日")
    ]
    assert sum(z[2] for z in cal) * 4 == 500
    data = [
        [
            "方案",
            "轮",
            "周",
            "星期",
            "每组场数",
            "第1组主/客",
            "第2组主/客",
            "第3组主/客",
            "第4组主/客",
        ]
    ]
    totals = [["label", "team", "km", "min227", "min217", "KA_to_SS"]]
    opening = [[0, 5], [1, 3], [2, 6], [4, 7]]
    children = [[0, 6], [1, 2], [3, 7], [5, 4]]

    def check(r, tag):
        assert len(r) == 42 and sorted(r[0]) == opening and sorted(r[8]) == children
        assert Counter(tuple(g) for rd in r for g in rd) == Counter(
            {(i, j): 3 for i in range(8) for j in range(8) if i != j}
        )
        trips = [[] for _ in range(8)]
        for j, rd in enumerate(r):
            assert (
                sorted(x for g in rd for x in g) == list(range(8))
                and len({L[h] for h, a in rd}) == 4
            )
            for h, a in rd:
                trips[h].append(h)
                trips[a].append(h)
            if tag != "control":
                data.append(
                    list(map(str, [tag, j + 1, *cal[j]]))
                    + [teams[h] + "/" + teams[a] for h, a in sorted(rd)]
                )
        if tag != "IV":
            assert all({h for h, a in x} == {h for h, a in y} for x, y in zip(r, s["paper"]))
            assert all(
                0 < sum(x == i for x in trip[j : j + 3]) < 3
                for i, trip in enumerate(trips)
                for j in range(40)
            )
        assert [
            sum(cal[j][2] for j, x in enumerate(t) if x == i) for i, t in enumerate(trips)
        ] == [62, 62, 62, 63, 62, 63, 63, 63]
        freq = [Counter((L[x], L[y]) for x, y in zip(t, t[1:])) for t in trips]

        def apply(table):
            return [sum(n * table[a][b] for (a, b), n in c.items()) for c in freq]

        cost = apply(km)
        time = apply(tm)
        alt = [x - 10 * c[3, 0] for x, c in zip(time, freq)]
        same = sum(g in y for x, y in zip(r, r[1:]) for g in x)
        undo = sum(g[::-1] in y for x, y in zip(r, r[1:]) for g in x)
        if tag == "control":
            assert cost == control["km10"] and 0.85 < pstdev(cost) / 10 < 0.86
            return
        for i, name in enumerate(teams):
            totals.append(
                list(map(str, [tag, name, cost[i] / 10, time[i], alt[i], freq[i][3, 0]]))
            )
        y = s["schedules"][tag]
        assert (cost, time, alt, [same, undo]) == (
            y["km10"],
            y["t227"],
            y["t217"],
            y["adjacent"],
        )
        if tag == "IV":
            diff = [x - z for x, z in zip(time, s["t5"])]
            assert diff == [20, 10, 10, 30, 0, 0, 0, 0] and alt == s["t5"]
            # Exhaust all possible corrections to ONE directed off-diagonal cell.
            matches = []
            for a, b in permutations(range(7), 2):
                if not freq[0][a, b]:
                    continue
                if all(x * freq[0][a, b] == diff[0] * c[a, b] for x, c in zip(diff, freq)):
                    matches.append((a, b))
            assert matches == [(3, 0)] and freq[0][3, 0] == 2
        if tag in ["IV", "VI"]:
            assert max(abs(a - b) for a, b in zip(cost, s["reported"][int(tag == "VI")])) <= 5
        else:
            assert mean(cost) < 70922.25
        if tag == "VI":
            assert cost == [71854, 71640, 72530, 72063, 69803, 68665, 68985, 71838] and [
                same,
                undo,
            ] == [0, 29]
        if tag == "A":
            assert (
                cost == s["km10"]
                and 8 * sum(x * x for x in cost) - sum(cost) ** 2 == 63
                and (same, undo) == (8, 27)
            )
        if tag == "B":
            assert (same, undo) == (0, 29) and 8 * sum(x * x for x in cost) - sum(
                cost
            ) ** 2 == 24896999
        if tag == "C":
            assert (
                same + undo == 0 and 8 * sum(x * x for x in cost) - sum(cost) ** 2 == 56601020
            )
        if tag == "D":
            assert time == [5796] * 8
        if tag == "E":
            assert alt == [5793] * 8

    for tag in ["IV", "VI", "A", "B", "C", "D", "E"]:
        entry = {"IV": "league", "VI": "paper", "A": "candidate"}.get(tag)
        check(s[entry] if entry else s["schedules"][tag]["rounds"], tag)
    check(control["candidate"], "control")
    for file, expected in [("02-rounds", data), ("02-totals", totals)]:
        with (E / (file + ".csv")).open(encoding="utf-8-sig", newline="") as stream:
            assert list(csv.reader(stream)) == expected
    # Completion only checks that the home, pair and streak quotas can be extended.
    tail = load("02-tail")
    assert len(tail) == 8
    for rd in tail:
        assert (
            sorted(x for g in rd for x in g) == list(range(8))
            and len({L[h] for h, a in rd}) == 4
        )
    for tag in "ABCDE":
        t = s["candidate"] if tag == "A" else s["schedules"][tag]["rounds"]
        u = [t[0]] * 2 + [r for rd in t[1:] for r in [rd] * 3] + tail
        assert len(u) == 133
        assert Counter(tuple(sorted(g)) for rd in u for g in rd) == Counter(
            {x: 19 for x in combinations(range(8), 2)}
        )
        for i, w in enumerate([67, 67, 67, 66, 67, 66, 66, 66]):
            h = [i in {j for j, k in rd} for rd in u]
            assert sum(h) == w and all(0 < sum(h[j : j + 7]) < 7 for j in range(127))
        if tag == "C":
            assert all(
                not (set(map(frozenset, x)) & set(map(frozenset, y)))
                for x, y in zip(t + tail, (t + tail)[1:])
            )
    # Exact single-team itinerary bounds with home rounds fixed. Contests between other teams relaxed.
    from sports_limits import fixed

    assert (
        fixed(s["matrix"], s["paper"], 2)[0] == 71664
        and fixed(s["matrix"], s["paper"], 5)[1] == 69194
    )
    for val in [217, 227]:
        tab = [[val if (i, j) == (3, 0) else tm[i][j] for j in L] for i in L]
        assert fixed(tab, s["paper"], 2)[0] == 5971 and fixed(tab, s["paper"], 5)[1] == 5846
    # Bounds on any schedule without ordered repeat and with at most 2 series away.
    d = s["matrix"]
    for i, expected in [(2, (0, 56675)), (5, (-39, 26835))]:

        @lru_cache(None)
        def bounds(rem):
            if not sum(rem):
                return (0, 0)
            j = next(j for j in range(8) if rem[j])
            x = list(rem)
            x[j] -= 1
            vals = [bounds(tuple(x))]
            for v in range(j + 1, 8):
                if not x[v]:
                    continue
                x[v] -= 1
                lo, hi = bounds(tuple(x))
                x[v] += 1
                for a, b in [(j, v), (v, j)]:
                    z = d[a][i] + d[i][b] - d[a][b]
                    vals.append((lo + z, hi + z))
            return min(a for a, b in vals), max(b for a, b in vals)

        lo, hi = bounds(tuple(3 * (j != i) for j in range(8)))
        assert (lo, hi) == expected
        base = 3 * sum(d[i][j] + d[j][i] for j in range(8))
        if i == 2:
            assert base - hi - max(x[i] for x in d) == 70620
        if i == 5:
            assert base - lo - d[i][0] == 69194
    return "500 games, distance sigma 0.099216 km, two time optima 5796 / 5793, strict lower bounds 35.65 / 61.75 km, 32-game quota extension"


def geometry(n):
    V = sorted(
        p
        for p in product(range(2 * n), repeat=3)
        if sum(p) == 2 * n - 1 and sum(x % 2 for x in p) == 1
    )

    def near(a, b):
        return sum(abs(i - j) for i, j in zip(a, b)) == 2

    adj = [{j for j, w in enumerate(V) if near(p, w)} for p in V]
    triangles = [
        (i, j, k) for i, s in enumerate(adj) for j in s if i < j for k in s & adj[j] if j < k
    ]
    hexes = [
        tuple(i for i, w in enumerate(V) if near(p, w))
        for p in product(range(1, 2 * n, 2), repeat=3)
        if sum(p) == 2 * n - 1
    ]
    delta = []
    for p in V:
        k = next(i for i, x in enumerate(p) if x % 2)
        a = (k + 1) % 3
        b = (k + 2) % 3
        delta.append((n * a + p[a] // 2, n * b + p[b] // 2))
    return V, triangles, hexes, delta


def three():
    s = load("03")
    n = 6
    V, T, H, edges = geometry(n)
    assert (len(V), len(T), len(H)) == (63, 31, 15) and all(len(h) == 6 for h in H)
    # Rank certificate over the rationals via full row rank modulo two.
    pivots = {}
    for face in T + H:
        v = sum(1 << i for i in face)
        while v and v.bit_length() in pivots:
            v ^= pivots[v.bit_length()]
        assert v
        pivots[v.bit_length()] = v
        assert Counter(edges[i][0] for i in face) == Counter(edges[i][1] for i in face)
    graph = {0}
    for _ in range(18):
        graph.update(x for e in edges if graph.intersection(e) for x in e)
    assert len(graph) == 18 and len(pivots) == 63 - 17

    def board(x):
        w = tuple(32 + x[i] - x[j] for i, j in edges)
        assert sorted(w) == list(range(1, 64))
        assert all(sum(w[i] for i in f) == 32 * len(f) for f in T + H)
        return w

    example = board(sum(s["example"], []))
    Vmap = {v: i for i, v in enumerate(V)}
    transforms = [[Vmap[tuple(v[j] for j in p)] for v in V] for p in permutations(range(3))]

    def canon(w):
        return min(bytes(w[i] for i in p) for p in transforms)

    seen = set()
    counts = Counter()
    for row in (E / "03-boards.jsonl").read_text(encoding="utf8").splitlines():
        u = json.loads(row)
        w = board(u)
        x, y, z = u[0] - u[6], u[6] - u[12], u[12] - u[0]
        assert x < y <= 0 < z
        counts[f"{z}-{-y}"] += 1
        seen.add(canon(w))
        seen.add(canon([64 - v for v in w]))
    assert set(s["counts"]) == {f"{t}-{b}" for t in range(1, 32) for b in range((t + 1) // 2)}
    assert all(counts[a] == v for a, v in s["counts"].items())
    assert canon(example) in seen and len(seen) == 25776
    # Put the canonical set in the same row order as Park's published notebook;
    # a fixed row-major byte sequence permits a class-by-class comparison by hash.
    rows = sorted(V, key=lambda v: (-v[0], v[1]))
    ix = [[Vmap[tuple(v[j] for j in p)] for v in rows] for p in permutations(range(3))]
    lab = set()
    representatives = set()
    for w in seen:
        orbit = [bytes(w[i] for i in sig) for sig in ix]
        lab.update(orbit)
        representatives.add(min(orbit))
    ref = load("03-check")
    assert len(lab) == 154656 and len(representatives) == ref["classes"] == 25776
    assert hashlib.sha256(b"".join(sorted(representatives))).hexdigest() == ref["sha256"]
    assert sum(1 for w in representatives if 32 in (w[0], w[51], w[62])) == 3808
    for a in ref["mean_positions"]:
        cols = [i for i, v in enumerate(rows) if sorted(v, reverse=True) == a["orbit"]]
        assert sum(w.index(32) in cols for w in representatives) == a["count"]
        assert (
            sorted({w[j] for w in representatives for j in cols})
            == a["support"]
            == list(range(1, 64))
        )
    from clueproof import inspect

    inspect(lab, load("03-clues"))
    return "14792 normalized witnesses, 25776 classes (exhaustion separate), 154656 boards, fixed/adaptive clues 8/5"


def four():
    # Counting checks at the small boundary and beyond. The proof for all n is in 04.
    for n in range(20, 501):
        m = n // 2
        assert comb(n - 1, 2) - (2 * n - 1) >= 2 * n and comb(n - 2, 2) - (4 * n - 1) >= 2 * n
        assert min(comb(n - i + 1, i - 1) for i in range(4, m + 1)) >= 2 * n
        assert 3 * n - 9 >= 2 * n and comb(m, 2) >= 2 * n and n - m - 1 <= m
    # Simulate all possible opening replies, checking the marker, at n=20 and 21.
    for n in [20, 21]:
        opener = (
            list(range(2)) + [1 << i for i in range(1, n)] + [1 + (1 << i) for i in range(1, n)]
        )
        for u in opener:
            z = u & ~1 or 1
            assert all(
                ((v ^ u) & z) and (v ^ u).bit_count() <= 3
                for v in opener
                if (v ^ u).bit_count() > 1
            )
        m = n // 2
        hmax = n - m - 1
        pool = range(n - m, n)
        # choose z=0, hubs 1..3, private markers 4..hmax
        C = {
            3: [frozenset((0, a, b)) for a, b in combinations(range(1, n), 2) if a < 4][: 2 * n]
        }
        for h in range(4, hmax + 1):
            C[h] = [frozenset((0, h, *u)) for u in combinations(pool, h - 2)][: 2 * n]
        assert all(len(set(C[h])) == 2 * n and all(len(v) == h for v in C[h]) for h in C)
        assert all(not (a < b) for h, k in combinations(C, 2) for a in C[h] for b in C[k])
    from burning import check

    a, b = check()
    assert (a, b) == (13740, 11)
    return f"quadratic threshold: {a} early histories, {b} penultimate patterns, dimension arithmetic; analytic argument in 04"


def five():
    def defect(n):
        a = isqrt(3 * n * n)
        W = 2 * a + 1

        def T(x):
            d = abs(x * x - 3 * n * n)
            y = (3 * n - x) * [0, 1, 2, 1][(x - n) % 4]
            assert (3 * d + y) % 2 == 0
            return max(y, (3 * d + y) // 2)

        if n in [2, 3]:
            return T(a), False, False
        u = 3 * n * n - a * a
        v = W - u
        I = max(W, 2 * u - v, 2 * v - u)
        t = min(T(a), T(a + 1))
        b = min(I, t)
        assert b == min(W, t)
        return b, b == W, t > W

    eq = only = 0
    small = []
    N = 10**6
    for n in range(2, N + 1):
        b, h, p = defect(n)
        eq += h
        only += p
        if h and n <= 300:
            small.append(n)
    assert (eq, only) == (16345, 16344)
    assert small == [24, 95, 129, 177, 248, 282] and [
        defect(i)[0] for i in [2, 3, 11, 41, 129, 153, 209, 306, 571]
    ] == [6, 8, 3, 104, 447, 3, 265, 12, 1448]
    return f"n=2..{N}: upper attained {eq}, strict parallel preference {only}, asymptotic density {(3 * sqrt(3) - 5) / 12:.9f}"


def six():
    # Exact coordinate pairs a+b*tau, dropping uniform powers of 2.
    # U,V,W in (1)-(4); integer codes +/-2=tau, +/-3=1/tau.
    def decode(k):
        a, b = [(0, 0), (1, 0), (0, 1), (-1, 1)][abs(k)]
        return (-a, -b) if k < 0 else (a, b)

    U = [[1, 1, 1, -1], [1, 1, -1, 1], [1, -1, 1, 1], [1, -1, -1, -1]]
    V = [[2, 0, -1, 3], [0, 2, -3, -1], [1, 3, 2, 0], [-3, 1, 0, 2]]
    W = [[3, -2, 0, 1], [2, 3, 1, 0], [0, -1, 3, -2], [-1, 0, 2, 3]]

    def dot(u, v):
        p = q = 0
        for (a, b), (c, d) in zip(u, v):
            p += a * c + b * d
            q += a * d + b * c + b * d
        return (p, q)

    rows = {}
    for i in range(300):
        w = [(int(j == i % 4), 0) for j in range(4)]
        for A in [U] * (i // 4 % 3) + [V] * (i // 12 % 5) + [W] * (i // 60):
            w = [dot(list(map(decode, r)), w) for r in A]
        assert dot(w, w) == (4 ** (i // 4 % 3 + i // 12 % 5 + i // 60), 0)
        rows[i + 1] = w
    neighbors = {i: set() for i in rows}
    for i, j in combinations(rows, 2):
        p, q = dot(rows[i], rows[j])
        assert (p * p + q * q, 2 * p * q + q * q) != (
            dot(rows[i], rows[i])[0] * dot(rows[j], rows[j])[0],
            0,
        )
        if p == q == 0:
            neighbors[i].add(j)
            neighbors[j].add(i)
    assert all(len(g) == 27 for g in neighbors.values())
    bases = {
        (a, b, c, d)
        for a in rows
        for b, c, d in combinations(sorted(x for x in neighbors[a] if x > a), 3)
        if c in neighbors[b] and d in neighbors[b] and d in neighbors[c]
    }
    assert len(bases) == 675 and set(Counter(i for b in bases for i in b).values()) == {9}
    r = load("06")
    A = list(map(tuple, r["bases"]))
    assert len(A) == len(set(A)) == len(r["removals"]) == 147 and set(A) <= bases
    cnt = Counter(i for b in A for i in b)
    assert len(cnt) == 294 and set(cnt.values()) == {2}
    for i, v in enumerate(r["removals"]):
        assert set(v) <= set(cnt) and len(set(v)) == 73
        assert all(len(set(v).intersection(b)) == int(j != i) for j, b in enumerate(A))
    assert sorted(set(rows) - set(cnt)) == [1, 7, 10, 183, 186, 189]
    return "300 rays, 675 bases, 147 critical bases, all 147 deletion assignments"


def seven():
    def test(X, Y, d):
        pts = set(map(tuple, d))
        assert len(pts) == len(d) and all(0 <= i <= X and 0 <= j <= Y for i, j in pts)
        assert len({(x + a, y + b) for x, y in pts for a, b in pts}) == (2 * X + 1) * (
            2 * Y + 1
        )
        return sum(abs(x - a) + abs(y - b) == 1 for (x, y), (a, b) in combinations(pts, 2))

    for i, c in enumerate(load("07")):
        assert len(c["old"]) == 24 and test(6, 6, c["old"]) == 16
        assert len(c["new"]) == 25 + i and test(6, 6, c["new"]) == [15, 14, 12, 8][i]
    for X in range(4, 25, 2):
        for Y in range(4, 25, 2):
            pts = [
                (x, y)
                for x in range(X + 1)
                for y in range(Y + 1)
                if (x + y) % 2 or (x in [0, X] and y in [0, Y])
            ]
            assert test(X, Y, pts) == 8 and len(pts) == 4 + (X * Y + X + Y) // 2
    return "121 rectangular constructions and four 6 x 6 trades"


def eight():
    s = load("08")
    S = list(map(tuple, s["base"]))
    assert len(set(S)) == len(S) == 74
    cube = set(product(range(7), repeat=3))
    assert set(S) <= cube
    V = S + sorted(cube - set(S))
    # Every pair lies on a unique maximal line. Group by its primitive vector
    # and the cross product of a point with that vector.
    blocks = defaultdict(set)
    for i, j in combinations(range(343), 2):
        p = V[i]
        w = [x - y for x, y in zip(V[j], p)]
        g = gcd(*w)
        u, v, z = (k // g for k in w)
        a, b, c = p
        key = (u, v, z, b * z - c * v, c * u - a * z, a * v - b * u)
        if next(t for t in (u, v, z) if t) < 0:
            key = tuple(-t for t in key)
        blocks[key].update((i, j))
    lines = {tuple(sorted(B)) for B in blocks.values() if len(B) >= 3}
    assert len(lines) == 4429 and lines == {tuple(sorted(b)) for b in s["lines"]}
    assert all(b[2] >= 74 for b in lines)
    secants = Counter({i: 0 for i in range(74, 343)})
    for b in lines:
        if b[1] < 74:
            secants.update(b[2:])
    assert min(secants.values()) == 2
    assert Counter(sum(i < 74 for i in line) for line in lines) == {0: 2132, 1: 1528, 2: 769}
    images = {
        frozenset(tuple(6 - p[j] if b else p[j] for j, b in zip(perm, flip)) for p in S)
        for perm in permutations(range(3))
        for flip in product(range(2), repeat=3)
    }
    assert (
        len(images) == 24
        and max(len(set(S) & other) for other in images if set(S) != other) == 30
    )
    # Extra weaker obstruction checked independently of Trade.cs.
    from exchange import pairs, run

    for r in range(1, 9):
        _, hits = run(S, r)
        if r < 8:
            assert not hits
        else:
            assert hits == [4612548035579216192]
    d = hits[0]
    out = [p for p, Q in pairs(S).items() if all(q & d for q in Q)]
    assert d.bit_count() == 8 and len(out) == 9
    left = {i for i in range(74) if not d >> i & 1} | {V.index(p) for p in out}
    assert sum(len(left.intersection(t)) >= 3 for t in lines) == 16
    return "74 valid, 4429 lines regenerated, 8-drop barrier (12-drop census separate)"


def nine():
    from census34 import exhaust

    s = load("09")

    def valid(layers, cap, width=4):
        n = len(layers)
        A = {}
        assert n >= 3
        for k, layer in enumerate(layers):
            assert len(layer) == 3 * width
            for j, c in enumerate(layer):
                v = (j // width, j % width, k)
                A[v] = int(c)
                assert 0 <= int(c) < cap

        def nbrs(a):
            for i, m in enumerate([3, width, n]):
                for e in [-1, 1]:
                    yield tuple((q + e) % m if j == i else q for j, q in enumerate(a))

        for v in A:
            for w in nbrs(v):
                assert A[v] != A[w]
                assert (
                    sum(A[r] == A[w] for r in nbrs(v)) == 1
                    or sum(A[r] == A[v] for r in nbrs(w)) == 1
                )

    def norm(w):
        p = {}
        return "".join(p.setdefault(x, str(len(p))) for x in w)

    assert all(not exhaust(n, c, 6, 3)[0] for n, c in [(3, True), (4, False)])
    assert set(s["three_three"]) == set(map(str, range(3, 9)))
    for n, L in s["three_three"].items():
        assert len(L) == int(n)
        valid(L, 7, 3)
    assert [
        (a, b, c)
        for a in range(3, 5)
        for b in range(a, 6)
        for c in range(b, 9)
        if a * b * c <= 72 and (a % 2 or b % 2 or c % 2)
    ] == [(3, 3, c) for c in range(3, 9)] + [(3, 4, c) for c in range(4, 7)]
    cycles = s["six"]
    assert len(cycles) == 24
    U = cycles[0]
    orb = {
        norm(
            U[(d * z + f) % 6][4 * a[x] + (b * y + c) % 4]
            for z in range(6)
            for x in range(3)
            for y in range(4)
        )
        for a in permutations(range(3))
        for b in [-1, 1]
        for c in range(4)
        for d in [-1, 1]
        for f in range(6)
    }
    assert len(orb) == 24 and orb == {norm("".join(s)) for s in cycles}
    for L in cycles:
        valid(L, 6)
        assert len(set(L)) == 6
        assert len(set("".join(L[:4]))) == 6
    A, c = exhaust(4, False)
    B, d = exhaust(5, False)
    assert len(A) == len(B) == 24
    assert [len(exhaust(n, False)[0]) for n in [1, 2, 3, 6]] == [980, 744, 40, 24]
    assert set(A) == {norm("".join(L[:4])) for L in cycles}
    assert set(B) == {norm("".join(L[:5])) for L in cycles}
    assert len({w[:48] for w in B}) == 24
    seven = {int(k): L for k, L in s["seven"].items()}
    for k, L in seven.items():
        assert k == len(L)
        valid(L, 7)
    base = [5, 7, 8, 9, 11]
    assert {n % 5 for n in base} == set(range(5))
    assert all(seven[n][:3] == seven[5][:3] for n in base)
    for n in base:
        valid(seven[n] + seven[5], 7)
    return "min odd-side counterexample 72 vertices; C3 x C4: 24 four-layer and 24 five-layer words, all have unique period-6 continuations, 7-color cycles checked"


def ten():
    a = load("10")
    assert a["n"] == 9
    # Two additional vertices 9 and 10. Build closed neighborhoods on the actual token graph.
    selected = (
        {frozenset(q + [9, 10]) for q in a["p"]}
        | {frozenset(q + [9]) for q in a["f"]}
        | {frozenset(q + [10]) for q in a["w"]}
        | {frozenset(q) for q in a["q"]}
    )
    V = [frozenset(x) for x in combinations(range(11), 4)]
    assert len(selected) == 45 and selected <= set(V)

    def covers(x, y):
        return x == y or len(x ^ y) == 2 and len((x ^ y) & {9, 10}) == 1

    hits = [sum(covers(v, u) for u in selected) for v in V]
    assert (
        min(hits) >= 1
        and len(hits) == 330
        and Counter(hits) == {1: 211, 2: 86, 3: 18, 4: 13, 5: 2}
    )
    from token45 import verify_lower

    verify_lower()
    return (
        f"minimum 45 covers all 330 states, multiplicity {dict(sorted(Counter(hits).items()))}"
    )


def main():
    args = sys.argv[1:]
    full = args == ["--full"]
    numbers = {str(i) for i in range(1, 11)} | {f"{i:02d}" for i in range(1, 11)}
    if not full and any(x not in numbers for x in args):
        raise SystemExit(
            "Usage: python -B rounds/03/verify.py [--full | 1 .. 10] (no arguments = all)"
        )
    selected = set() if full else set(map(int, args))
    start = time.perf_counter()
    if not selected:
        audit_ledger()
    for i, fn in enumerate([one, two, three, four, five, six, seven, eight, nine, ten], 1):
        if selected and i not in selected:
            continue
        print(f"{i:02d} PASS {fn()}", flush=True)
    if full:
        for script, args in [("checks/negative.py", []), ("viewer/build.py", ["--check"])]:
            subprocess.run(
                [sys.executable, "-I", "-S", "-B", "-X", "utf8", str(D / script), *args],
                cwd=D,
                check=True,
            )
    print(
        f"Done in {time.perf_counter() - start:.2f} seconds. No claim about external review or priority."
    )


if __name__ == "__main__":
    main()
