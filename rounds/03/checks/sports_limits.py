# SPDX-License-Identifier: MIT
from functools import lru_cache


def fixed(d, paper, i, same=False):
    # Every away run has length one or two. Other teams' choices are relaxed.
    hosts = [tuple(h for h, a in r) for r in paper]
    offers = [
        (next(h for h, a in r if a == i),) if k in (0, 8) and i not in hosts[k] else hosts[k]
        for k, r in enumerate(paper)
    ]

    @lru_cache(None)
    def reach(k, rem):
        if k == 42:
            return (0, 0) if sum(rem) == 0 else None
        if i in hosts[k]:
            return reach(k + 1, rem)
        xs = []
        for a in offers[k]:
            if not rem[a]:
                continue
            t = list(rem)
            t[a] -= 1
            pre = d[i][a] if k else 0
            if k == 41 or i in hosts[k + 1]:
                v = reach(k + 1, tuple(t))
                z = pre + (d[a][i] if k < 41 else 0)
                if v:
                    xs.append((v[0] + z, v[1] + z))
            else:
                assert k == 40 or i in hosts[k + 2]
                for b in offers[k + 1]:
                    if (a == b and not same) or not t[b]:
                        continue
                    t[b] -= 1
                    v = reach(k + 2, tuple(t))
                    t[b] += 1
                    z = pre + d[a][b] + (d[b][i] if k < 40 else 0)
                    if v:
                        xs.append((v[0] + z, v[1] + z))
        if xs:
            return min(x[0] for x in xs), max(x[1] for x in xs)

    return reach(0, tuple(3 * (j != i) for j in range(8)))
