# SPDX-License-Identifier: MIT
"""Finite audits of the persistent liminal burning proof. Universal steps are in 04.md."""

from itertools import combinations, product
from math import comb


def sets(U, k):
    return map(frozenset, combinations(sorted(U), k))


def ignition(H, B):
    i = len(H) + 1
    return all(len(C ^ B) > i - j for j, C in enumerate(H, 1))


def final_tests(H, stars, pairs):
    # A target with missing set R survives source j up to n-2 iff
    # |A_j| + |R| - 2|A_j intersect R| < j+2.
    targets = [frozenset([a]) for a in stars] + list(pairs)
    assert all(len(r ^ u) < j + 2 for r in targets for j, u in enumerate(H, 1))
    assert len(targets) == 4
    assert len(targets[0] ^ targets[3]) == len(targets[1] ^ targets[2]) == 3


def hsets(X, Y, Z, K, U):
    a, b, c, d = range(4)
    Q = {a, b, c, d}

    def lift(first, other):
        outside = sorted(U - (Q | first | other))
        return [first, other | {outside[0]}, other | {outside[1]}]

    if len(X) == 4:
        if len(Y) == 4:
            return lift({a, d}, {a, b})
        return [{a, b}] + [{b, c, i} for i in sorted(Y - {a})]
    options = [{c, j} for j in sorted(U - {a, b, c}) if {c, j} & Y and {c, j} & Z]
    if len(Y) == 3:
        return lift(options[0], options[1])
    if options:
        return lift({a, d}, options[0])
    cand = [{c, u, v} for u in sorted(Y - {a, b}) for v in sorted(Z - {a, b})]
    return [{a, d}, cand[0], cand[1]]


def lower_patterns():
    # Four outside labels cover the union of two two-element tails; the rest
    # provide spare labels when an H is padded to size three.
    U = set(range(12))
    Q = set(range(4))
    a, b, c, d = range(4)
    old = [{a, b} | e for e in sets(U - {a, b}, 2)]
    count = 0
    for X in [Q, {a, c}, {c, d}]:
        K = {c, d} if X == {a, c} else {a, c}
        new = [{a if len(X) == 4 else c} | e for e in sets(U - Q, 2)]
        for Y in old + new:
            if not ignition([set(), X], Y):
                continue
            fourth = [K | e for e in sets(U - Q, 2)]
            assert sum(not ignition([set(), X, Y], Z) for Z in fourth) <= 1
            for Z in old + fourth:
                H = [set(), X, Y, Z]
                if not ignition(H[:-1], Z):
                    continue
                if len(X) == 4 and len(Y) == 3:
                    stars, pairs = (c, d), ({a, c}, {a, d})
                else:
                    stars, pairs = (a, b), ({a, c}, {b, c})
                final_tests(H, stars, pairs)
                assert all(K & p for p in pairs)
                assert len(X - K) >= (2 if len(X) == 4 else 1)
                assert all(W - K for W in [Y, Z])
                B = hsets(X, Y, Z, K, U)
                assert list(map(len, B)) == [2, 3, 3]
                assert all(not x <= y and not y <= x for x, y in combinations(B, 2))
                assert len(Q.union(*B)) <= 9
                for F in B:
                    assert len(F & X) >= (2 if len(X) == 4 else 1)
                    assert F & Y and F & Z and F & K
                    assert all(p - F for p in pairs)
                count += 1
    return count


def upper_patterns():
    # Normalize A2. Once A3 is chosen only cells of the Venn partition matter
    # to A4. Test the last-but-one ignition against all allowed replies.
    U = frozenset(range(14))
    n = len(U)
    count = 0
    candidates = [U - l for i in range(3) for l in sets(U, i)]
    for m in (2, 3):
        A = frozenset(range(m))
        for l in (3, 4):
            for c in range(m + 1):
                B = frozenset(range(c)) | frozenset(range(m, m + l - c))
                if len(A ^ B) <= 1:
                    continue
                parts = [A & B, A - B, B - A, U - (A | B)]
                for sizes in product(*(range(min(5, len(z)) + 1) for z in parts)):
                    if sum(sizes) not in (4, 5):
                        continue
                    C = frozenset().union(*(sorted(z)[:s] for z, s in zip(parts, sizes)))
                    H = [frozenset(), A, B, C]
                    if not ignition(H[:-1], C):
                        continue
                    top = [U] + [U - {a} for a in U]
                    survivors = [
                        W
                        for W in top
                        if all(len(W ^ x) > n - 1 - j for j, x in enumerate(H, 1))
                    ]
                    if len(survivors) < 2:
                        continue
                    assert len(survivors) == 2
                    bad = [
                        L
                        for L in candidates
                        if all(len(L ^ x) > n - 2 - j for j, x in enumerate(H, 1))
                        and all(len(L ^ W) > 1 for W in survivors)
                    ]
                    assert len(bad) <= 1
                    count += 1
    return count


def check():
    for n in range(80, 4097):
        m = n - 6
        t = m // 4
        k = comb(n - 16, 2)
        h = m - 4 - t
        assert comb(t, 2) >= m and comb(h, 3) >= k
        assert m // 2 - 3 <= h - 3 and m - (m // 2 + 1) - 6 <= h - 3 and (m - 9) > m // 2
        assert comb(n - 4, 2) - 1 >= k
        assert k < comb(n, 2) + 9 * n and 10 * n - 25 <= comb(n, 2) + 9 * n
        assert 1 + n + comb(n, 2) + 6 * n - 16 + 2 * (n + 1) < comb(n, 2) + 9 * n
    a = lower_patterns()
    b = upper_patterns()
    assert (a, b) == (13740, 11)
    return a, b


if __name__ == "__main__":
    print(check())
