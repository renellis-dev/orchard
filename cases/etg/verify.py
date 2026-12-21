# SPDX-License-Identifier: MIT
"""Exact proof checker for the subdivided K4 half and the ten-vertex bridge.

Plain Python 3.10+. This code never imports a solver. All expansions, including
the two strict Sylvester tests per cell, use integers. See proof.md for why
the checked polynomial identities suffice over the reals.
"""

import argparse
import json
import re
from collections import Counter, defaultdict
from itertools import combinations, product
from pathlib import Path

ROOT = Path(__file__).resolve().parent
STARS = ("345", "246", "125", "036", "017")
PAIRS = list(combinations(range(8), 2))
EDGES = [p for t in STARS for p in combinations(map(int, t), 2)]
LABELS = (
    "AABBACCC", "AACCABBC", "ABAABCCC", "ABABACCC", "ABCCAABC",
    "ABCCBAAC", "BAAABCCC", "BABAACCC", "BACCABAC", "BACCBAAC",
)
SYMMETRIES = ("01234567", "10654327", "10324657", "01564237")
SIZES = {0: 198, 2: 205, 3: 216}
K, L = 24, 5
N = len(PAIRS)


def check(condition, message):
    if not condition:
        raise ValueError(message)


def unique(items):
    check(len(dict(items)) == len(items), "duplicate JSON key")
    return dict(items)


def read(cell):
    path = ROOT / "certificates" / f"{cell}.json"
    return json.loads(path.read_text(encoding="ascii"), object_pairs_hook=unique)


def dist(a, b):
    return 0 if a == b else 6 if "B" in (a, b) else 8


def point(word):
    return [1] + [dist(word[i], word[j]) for i, j in PAIRS]


def check_graph():
    # Reconstruct the half from K4 on 0..3 with 23 replaced by 24,43.
    ends = [(3, 4), (2, 4), (1, 2), (0, 3), (0, 1), (0, 2), (1, 3), (4, 5)]
    actual = {p for p in PAIRS if set(ends[p[0]]) & set(ends[p[1]])}
    check(N == 28 and len(EDGES) == len(actual) == 15 and set(EDGES) == actual,
          "wrong half")
    check(len(set(LABELS)) == len(set(map(tuple, map(point, LABELS)))) == 10,
          "repeated center")
    for word in LABELS:
        check(word[7] == "C" and Counter(word) == Counter("AAABBCCC"), "class sizes")
        counts = Counter("".join(sorted((word[i], word[j]))) for i, j in EDGES)
        check(counts == {"AA": 1, "AB": 4, "AC": 6, "BC": 4}, "edge counts")
        check(sum(dist(word[i], word[j]) for i, j in EDGES) == 96, "attainment")
    # Diagonal, triangle and Ptolemy checks include repeated labels.
    for a, b, c, d in product("ABC", repeat=4):
        check(dist(a, b) <= dist(a, c) + dist(c, b), "triangle")
        check(dist(a, b)*dist(c, d) <= dist(a, c)*dist(b, d) + dist(a, d)*dist(b, c),
              "Ptolemy")
    # q(A,B,C) = (-A+3B-C)^2 + 8(A-C)^2, checked coefficientwise.
    for i, a in enumerate("ABC"):
        for j, b in enumerate("ABC"):
            check(9 - 2*dist(a, b) == (-1, 3, -1)[i]*(-1, 3, -1)[j]
                  + 8*(1, 0, -1)[i]*(1, 0, -1)[j], "mass identity")
    # Gluing introduces no choice once cross distances are forced (proof.md).
    words = [a + b[:7] for a, b in product(LABELS, repeat=2)]
    check(len({tuple(dist(s[i], s[j]) for i, j in combinations(range(15), 2))
               for s in words}) == 100, "full witnesses")
    # Verify the grouping dimensions, short-side condition and predicted value.
    x, y, z = 8, 12, 8
    check((x+y)*z > x*y and 3*(x*y + y*z + z*x)**2 == 64*4*x*y*z, "grouping")


def coverage():
    covered = set()
    for perm in SYMMETRIES:
        p = list(map(int, perm))
        check(sorted(p) == list(range(8)) and p[7] == 7, "permutation")
        check({tuple(sorted([p[i], p[j]])) for i, j in EDGES} == set(EDGES),
              "objective symmetry")
        acts = ["".join(word[i] for i in p) for word in LABELS]
        check(set(acts) == set(LABELS), "center symmetry")
        covered.update(acts[j] for j in SIZES)
    check(covered == set(LABELS), "missing nearest-center cell")


# An affine polynomial is a coefficient map. Coordinate 0 denotes the constant.
ONE = {0: 1}


def combine(*terms):
    out = defaultdict(int)
    for w, form in terms:
        for k, a in form.items():
            out[k] += w*a
    return {k: a for k, a in out.items() if a}


def X(i, j):
    check(0 <= i < 8 and 0 <= j < 8 and i != j, "pair")
    return {1 + PAIRS.index(tuple(sorted((i, j)))): 1}


def mass(w):
    check(len(w) == 8 and all(0 <= a for a in w), "mass")
    return combine((9*sum(w)**2, ONE), *((-4*w[i]*w[j], X(i, j)) for i, j in PAIRS))


def indices(tag, count):
    check(re.fullmatch("[0-7]" * count, tag[1:]) and len(set(tag[1:])) == count,
          f"bad site indices {tag!r}")
    return tuple(map(int, tag[1:]))


def digits(s, count):
    check(re.fullmatch("[0-9]" * count, s), f"bad weights {s!r}")
    return list(map(int, s))


def affine(name, cell):
    if name == "1":
        return ONE
    kind = name[:1]
    if kind in ("d", "u"):
        d = X(*indices(name, 2))
        return d if kind == "d" else combine((9, ONE), (-1, d))
    if kind in ("t", "e"):
        i, j, k = indices(name, 3)
        a, b, c = X(i, j), X(j, k), X(i, k)
        if kind == "t":
            return combine((1, a), (1, b), (-1, c))
        return combine((81, ONE), (-4, a), (-4, b), (-4, c))
    if kind == "m":
        return mass(digits(name[1:], 8))
    if kind == "v":
        h, = digits(name[1:], 1)
        check(h != cell, "self comparison")
        a, b = point(LABELS[cell]), point(LABELS[h])
        c = {i: 2*(a[i]-b[i]) for i in range(1, N+1)}
        c[0] = sum(t*t for t in b) - sum(t*t for t in a)
        return c
    raise ValueError(f"unknown affine form {name!r}")


def multiply(a, b):
    out = defaultdict(int)
    for i, u in a.items():
        for j, v in b.items():
            out[min(i, j), max(i, j)] += u*v
    return dict(out)


def row(tag, cell):
    """Rows on the nonnegative side of the identity."""
    if "*" in tag:
        left, right = tag.split("*")
        return multiply(affine(left, cell), affine(right, cell))
    if tag.startswith("q"):
        return multiply(ONE, mass(digits(tag[1:], 8)))
    if tag.startswith("p"):
        i, j, k, h = indices(tag, 4)
        return combine((1, multiply(X(i, k), X(j, h))), (1, multiply(X(i, h), X(j, k))),
                       (-1, multiply(X(i, j), X(k, h))))
    if tag.startswith("s"):
        w = digits(tag[1:], 16)
        r, s = w[:8], w[8:]
        a, b, c = mass(r), mass(s), mass([u+v for u, v in zip(r, s)])
        gap = combine((1, a), (-1, b))
        return combine((2, multiply(combine((1, a), (1, b)), c)),
                       (-1, multiply(gap, gap)))
    raise ValueError(f"unknown row {tag!r}")


def positive_definite(matrix):
    """Bareiss elimination. The pivots are the successive leading determinants."""
    m = matrix
    check(m and all(len(r) == len(m) for r in m) and m == list(map(list, zip(*m))),
          "square symmetric matrix required")
    previous = 1
    while m:
        pivot = m[0][0]
        check(pivot > 0, f"nonpositive pivot at remaining dimension {len(m)}")
        new = []
        for r in m[1:]:
            tail = []
            for v, z in zip(r[1:], m[0][1:]):
                a, b = divmod(pivot*v - r[0]*z, previous)
                check(b == 0, "inexact Bareiss step")
                tail.append(a)
            new.append(tail)
        previous, m = pivot, new
    return previous


def expansion(cell, weights):
    check(type(weights) is dict and len(weights) == SIZES[cell], "wrong row count")
    check("bads*1" in weights and "q11111111" in weights, "missing strict or mass row")
    d_terms, rows = [], []
    bounds = {"1": 1, "d": 9, "u": 9, "t": 18, "e": 81, "v": 2592}
    bound = 0
    c = point(LABELS[cell])
    for tag, weight in weights.items():
        check(type(weight) is int and weight > 0, "strictly positive integer required")
        if tag.startswith("bads*"):
            s = tag[5:]
            check(s[:1] in bounds, "unbounded multiplier")
            d_terms.append((weight, affine(s, cell)))
            bound += weight*bounds[s[0]]
        else:
            poly = row(tag, cell)
            check(sum(v*c[i]*c[j] for (i, j), v in poly.items()) == 0, f"loose {tag}")
            rows.append((weight, poly))
    # Form the difference (96 - F)D - sum(nonnegative rows) directly.
    deficit = combine((96, ONE), *((-1, X(i, j)) for i, j in EDGES))
    residual = combine((1, multiply(deficit, combine(*d_terms))), (-1, combine(*rows)))
    h = [[0]*(N+1) for _ in c]
    for (i, j), v in residual.items():
        h[i][j] += v
        h[j][i] += v
    check(all(sum(a*b for a, b in zip(r, c)) == 0 for r in h), "stationarity failed")
    b = [r[1:] for r in h[1:]]
    return len(d_terms), bound, b


def verify(cell, weights):
    count, bound, b = expansion(cell, weights)
    det = positive_definite(b)
    check(bound <= L**2*weights["q11111111"], "weak mass estimate")
    stronger = [[9*K**2*a - (2*bound if i == j else 0) for j, a in enumerate(r)]
                for i, r in enumerate(b)]
    positive_definite(stronger)
    return count, bound, det


def reject(f, *args):
    try:
        f(*args)
    except ValueError:
        return
    raise ValueError("negative control unexpectedly accepted")


def tests():
    a = read(0)
    reject(unique, [("a", 1), ("a", 2)])
    reject(positive_definite, [[1, 2], [2, 1]])
    reject(positive_definite, [[1, 1], [1, 1]])
    reject(positive_definite, [[2, 1], [0, 1]])
    reject(row, "p0127*1", 0)
    reject(row, "p0012", 0)
    reject(row, "s111111110000000-", 0)
    reject(row, "bads*bads", 0)
    reject(row, "v0*1", 0)
    reject(verify, 0, dict(a, **{"bads*1": a["bads*1"]+1}))
    reject(verify, 0, dict(a, q11111111=True))
    reject(verify, 0, dict(a, q11111111=-1))
    reject(verify, 0, dict(a, q11111111=1.0))
    reject(verify, 0, dict(a, q11111111=0))
    reject(verify, 2, a)
    print("15 negative controls rejected.")


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--self-test", action="store_true")
    args = p.parse_args()
    check_graph()
    coverage()
    print("5 stars, 15 edges per half. 10 centers in 3 orbits. 100 labelled gluings.")
    for cell in SIZES:
        weights = read(cell)
        n, d, det = verify(cell, weights)
        print(f"Cell {cell}: {len(weights)} rows ({n} multiplier terms), "
              f"D <= {d}, det(B) has {len(str(det))} digits.")
    print(f"All {sum(SIZES.values())} rows exact. Local stability K={K}, L={L}.")
    print("Sharp sums 32/3, 64/3. The tensor application uses external hypotheses.")
    if args.self_test:
        tests()


if __name__ == "__main__":
    main()
