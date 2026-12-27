# SPDX-License-Identifier: MIT
"""Enumerate all 6-colorings up to renaming colors, checking a P4 only at its last vertex."""

from itertools import product


def exhaust(n, cycle, cap=6, bsize=4):
    V = list(product(range(n), range(3), range(bsize)))

    def adjacent(i, j):
        a, b = V[i], V[j]
        if a[0] == b[0]:
            return (a[1] != b[1] and a[2] == b[2]) or (
                a[1] == b[1] and abs(a[2] - b[2]) in (1, bsize - 1)
            )
        return a[1:] == b[1:] and (abs(a[0] - b[0]) == 1 or cycle and abs(a[0] - b[0]) == n - 1)

    k = len(V)
    A = [[j for j in range(k) if i != j and adjacent(i, j)] for i in range(k)]
    earlier = [[j for j in a if j < i] for i, a in enumerate(A)]
    dangerous = [set() for _ in V]
    for a in range(k):
        for b in A[a]:
            for c in A[b]:
                for d in A[c]:
                    path = [a, b, c, d]
                    if len(set(path)) < 4:
                        continue
                    last = max(path)
                    p = path.index(last)
                    danger = path[(p + 2) % 4]
                    w, z = sorted((path[p - 1], path[(p + 1) % 4]))
                    dangerous[last].add((danger, w, z))
    colors = [0] * k
    cnt = [0] * (k + 1)
    result = []

    def go(i, h):
        cnt[i] += 1
        if i == k:
            result.append("".join(map(str, colors)))
            return
        ban = {colors[j] for j in earlier[i]}
        for j, a, b in dangerous[i]:
            if colors[a] == colors[b]:
                ban.add(colors[j])
        for c in range(min(cap, h + 1)):
            if c not in ban:
                colors[i] = c
                go(i + 1, max(c + 1, h))

    go(0, 0)
    return result, cnt
