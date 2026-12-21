# SPDX-License-Identifier: MIT
"""Second proof checker. Rebuild the graph from endpoints, enumerate triples,
interpolate from values only, and use rational Schur complements in reverse
order. No import from verify.py, the discovery code or any external library.
"""

import json
from fractions import Fraction
from itertools import combinations, permutations, product
from pathlib import Path


def require(ok):
    if not ok:
        raise ArithmeticError("inconsistent certificate or geometry")


# K4 on a,b,c,d with cd subdivided by s. A new half-edge goes to the port p.
endpoints = ("ds", "cs", "bc", "ad", "ab", "ac", "bd", "sp")
vertices = range(len(endpoints))
pairs = list(combinations(vertices, 2))[::-1]
edges = [(i, j) for i, j in pairs if any(c in endpoints[j] for c in endpoints[i])]
automorphisms = []
for image in permutations(range(7)):
    p = image + (7,)
    if all(tuple(sorted((p[i], p[j]))) in edges for i, j in edges):
        automorphisms.append(p)
require(len(edges) == 15 and len(automorphisms) == 4)
triangle = ((0, 6, 8), (6, 0, 6), (8, 6, 0))
scores = {}
for u in product(range(3), repeat=8):
    scores[u] = sum(triangle[u[i]][u[j]] for i, j in edges)
require(max(scores.values()) == 96)
winners = [w for w, v in scores.items() if v == 96]
words = [w for w in winners if w[-1] == 2]
require(len(winners) == 20 and len(words) == 10)
centers = [tuple(triangle[w[i]][w[j]] for i, j in pairs) for w in words]
orbits = sorted({min(tuple(w[i] for i in p) for p in automorphisms) for w in words})
reps = [words.index(w) for w in orbits]
require(reps == [0, 2, 3])


def data(cell):
    def parse(items):
        require(len(items) == len(dict(items)))
        return dict(items)
    doc = Path(__file__).parent / "certificates" / f"{cell}.json"
    parsed = json.loads(doc.read_bytes(), object_pairs_hook=parse)
    require(all(type(v) is int and v > 0 for v in parsed.values()))
    require(parsed["bads*1"] > 0)
    return parsed


def evaluation(raw, cell, point):
    """Substitute a concrete integer point. Coordinate order is reversed."""
    d = [[0]*8 for _ in vertices]
    for (i, j), value in zip(pairs, point, strict=True):
        d[i][j] = d[j][i] = value
    ss = [sum((x-y)**2 for x, y in zip(point, c)) for c in centers]
    cache = {"1": 1, "bads": sum(d[i][j] for i, j in edges) - 96}

    def m(w):
        return sum(w[i]*w[j]*(9-2*d[i][j]) for i in vertices for j in vertices)

    def lookup(token):
        if token in cache:
            return cache[token]
        kind, *args = token
        v = list(map(int, args))
        if kind in "qm":
            require(len(v) == 8)
            z = m(v)
        elif kind == "s":
            require(len(v) == 16)
            a, b = v[:8], v[8:]
            x, y = m(a), m(b)
            z = (2*x+2*y)*m([a[i]+b[i] for i in vertices]) - (x-y)**2
        elif kind == "v":
            j, = v
            z = ss[j] - ss[cell]
        elif kind == "p":
            i, j, k, h = v
            z = d[i][h]*d[j][k] - d[i][j]*d[k][h] + d[i][k]*d[j][h]
        elif kind in "du":
            i, j = v
            z = d[i][j] if kind == "d" else 9-d[i][j]
        elif kind == "t":
            i, j, k = v
            z = d[j][i] - d[i][k] + d[k][j]
        elif kind == "e":
            require(len(v) == 3)
            z = m([v.count(i) for i in vertices])
        else:
            raise ValueError(token)
        cache[token] = z
        return z

    total = 0
    for name, w in raw.items():
        if "*" in name:
            a, b = name.split("*")
            require(b != "bads")
            val = lookup(a)*lookup(b)
        else:
            require(name[0] in "pqs")
            val = lookup(name)
        total -= w*val
    return total


def schur(m):
    q = [[Fraction(x) for x in r] for r in m]
    while q:
        col = q[-1][:-1]
        require(q[-1][-1] > 0)
        v = [x/q[-1][-1] for x in col]
        q = [[x-a*b for x, a in zip(r, col)] for r, b in zip(q, v)]


def interpolate(cell, raw):
    # 1 + 2n + n(n-1)/2 = 435 unisolvent evaluations for degree <= 2.
    calls = 0

    def f(*steps):
        nonlocal calls
        calls += 1
        x = list(centers[cell])
        for i, v in steps:
            x[i] += v
        return evaluation(raw, cell, x)

    require(f() == 0)
    n = len(pairs)
    b = [[0]*n for _ in pairs]
    values = [f((i, 1)) for i in range(n)]
    for i, v in enumerate(values):
        require(f((i, -1)) == v)
        b[i][i] = 2*v
        for j in range(i):
            b[i][j] = b[j][i] = f((j, 1), (i, 1)) - v - values[j]
    require(calls == 435)
    schur(b)
    bound = sum(w*{"1": 1, "u": 9, "d": 9, "t": 18, "e": 81, "v": 2592}[s[5]]
                for s, w in raw.items() if s.startswith("bads*"))
    require(bound <= 25*raw["q11111111"])
    for i in range(n):
        b[i][i] -= Fraction(2*bound, 9*24**2)
    schur(b)
    return calls


def full_orbits():
    # Every symmetry of the original graph fixes the unique bridge, and hence
    # acts within the two sides or swaps them. Canonical representatives:
    out = {}
    for u, v in product(words, repeat=2):
        key = tuple(sorted(min(tuple(x[i] for i in p) for p in automorphisms)
                           for x in (u, v)))
        out[key] = out.get(key, 0)+1
    return sorted(out.values())


if __name__ == "__main__":
    require(full_orbits() == [4, 16, 16, 16, 16, 32])
    print("6,561 words, 10 centers, 4 local symmetries, 6 global orbits.")
    count = sum(interpolate(j, data(j)) for j in reps)
    print(f"{count:,} exact evaluations and 6 reverse rational Schur tests passed.")
