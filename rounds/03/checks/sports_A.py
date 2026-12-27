# SPDX-License-Identifier: MIT
"""Optional exhaustive distance-variance search. Standalone Python 3.10+ with OR-Tools 9.14."""

import collections
import functools
import json
import math
import sys
from pathlib import Path

from ortools.sat.python import cp_model as cp

if not __debug__:
    raise SystemExit("Do not run with -O")
data = json.loads(
    (Path(__file__).resolve().parents[1] / "evidence" / "02.json").read_text(encoding="utf8")
)
d = data["matrix"]
B = data["paper"]


def sites(t):
    ans = []
    for r in t:
        w = {a: h for h, a in r}
        w.update({h: h for h, a in r})
        ans.append([w[i] for i in range(8)])
    return ans


def travel(t):
    L = sites(t)
    return [sum(d[a[i]][b[i]] for a, b in zip(L, L[1:])) for i in range(8)]


def rowsets(t, i, same=True):
    # Record, for each vector of away-host counts so far, every attainable cost.
    # Each digit in this vector is in base 8. Any overflow above three is discarded.
    L = sites(t)
    hosts = [tuple(j for j, g in enumerate(row) if g == j) for row in L]
    possible = [(L[k][i],) if k in (0, 8) and i not in h else h for k, h in enumerate(hosts)]
    groups = []
    k = 0
    while k < 42:
        if i in hosts[k]:
            k += 1
            continue
        if k == 41 or i in hosts[k + 1]:
            group = [
                ([j], (d[i][j] if k else 0) + (d[j][i] if k != 41 else 0)) for j in possible[k]
            ]
            groups.append((k, group, k != 41))
            k += 1
        else:
            assert k == 40 or i in hosts[k + 2]
            group = [
                ([a, b], (d[i][a] if k else 0) + d[a][b] + (d[b][i] if k != 40 else 0))
                for a in possible[k]
                for b in possible[k + 1]
                if same or a != b
            ]
            groups.append((k, group, False))
            k += 2
    # Single visits strictly before the last round can be reordered at fixed total cost.
    # Put these first in the DP, to omit them when backtracking at a specific price.
    groups.sort(key=lambda a: (not a[2], len(a[1])))
    active = {0: 1}
    base = 0
    trace = []
    for k, g, skip in groups:
        a = {}
        mn = min(x for r, x in g)
        base += mn
        ops = [(sum(1 << (j * 3) for j in r), x - mn, r) for r, x in g]
        if not skip:
            trace.append((k, ops, active))
        for p, s in active.items():
            for add, z, _ in ops:
                h = p + add
                if h & 0x924924:
                    continue
                a[h] = a.get(h, 0) | (s << z)
        active = a
    assert len(active) == 1 and next(iter(active)) == sum(
        3 << (j * 3) for j in range(8) if j != i
    )
    bits = next(iter(active.values()))
    trace.reverse()
    rs = [k + j for k, ops, _ in trace for j in range(len(ops[0][2]))]

    @functools.lru_cache(maxsize=5)
    def get(t):
        found = []
        v = []
        if t < base or not bits >> (t - base) & 1:
            return []

        def walk(ix, rem, p):
            if ix == len(trace):
                found.append(tuple(v))
                return
            k, ops, earlier = trace[ix]
            for add, z, r in ops:
                if rem < z or not (earlier.get(p - add, 0) >> (rem - z) & 1):
                    continue
                v.extend(r)
                walk(ix + 1, rem - z, p - add)
                del v[-len(r) :]

        walk(0, t - base, next(iter(active)))
        return found

    return base, bits, rs, get


def core(t, repeat=True):
    # Assign one distinct home opponent to each away team in each round.
    m = cp.CpModel()
    S = sites(t)
    y = {}
    flags = collections.defaultdict(list)
    for r, h in enumerate(S):
        hosts = [j for j in range(8) if h[j] == j]
        dom = cp.Domain.from_values(hosts)
        for i in range(8):
            if i == h[i]:
                continue
            y[r, i] = m.new_int_var_from_domain(dom, "")
            if r in (0, 8):
                m.add(y[r, i] == h[i])
            if not repeat and (r - 1, i) in y:
                m.add(y[r, i] != y[r - 1, i])
            for v in hosts:
                b = m.new_bool_var("")
                flags[i, v].append(b)
                m.add(y[r, i] == v).only_enforce_if(b)
                m.add(y[r, i] != v).only_enforce_if(b.Not())
        m.add_all_different([y[r, i] for i in range(8) if (r, i) in y])
    assert len(flags) == 56
    for f in flags.values():
        m.add(sum(f) == 3)
    return m, y


def regenerate(y, sl):
    return [sorted((sl.value(y[r, i]), i) for i in range(8) if (r, i) in y) for r in range(42)]


def score(v):
    return 8 * sum(x * x for x in v) - sum(v) ** 2


def window(a, low, width, ub, secs):
    sets = [[row + (j,) for j in range(width + 1) for row in g(low + j)] for b, w, rs, g in a]
    while True:
        marks = {}
        for i, U in enumerate(sets):
            if not U:
                return "pruned", ub, None
            for j, k in enumerate(a[i][2]):
                v = U[0][j]
                if all(row[j] == v for row in U):
                    if (k, v) in marks:
                        return "pruned", ub, None
                    marks[k, v] = i
        n = sum(map(len, sets))
        for i, U in enumerate(sets):
            rs = a[i][2]
            sets[i] = [
                row
                for row in U
                if all(marks.get((k, row[j]), i) == i for j, k in enumerate(rs))
            ]
        if sum(map(len, sets)) == n:
            break
    m, y = core(B)
    cost = []
    z = []
    for i, U in enumerate(sets):
        x = m.new_int_var(0, width, "")
        q = m.new_int_var(0, width * width, "")
        m.add_allowed_assignments([y[r, i] for r in a[i][2]] + [x], U)
        m.add_allowed_assignments([x, q], [(j, j * j) for j in range(width + 1)])
        cost.append(x)
        z.append(q)
    m.add_min_equality(0, cost)
    u = m.new_int_var(0, 8 * width, "")
    q = m.new_int_var(0, 64 * width**2, "")
    m.add(u == sum(cost))
    m.add_allowed_assignments([u, q], [(j, j * j) for j in range(8 * width + 1)])
    obj = 8 * sum(z) - q
    m.add(obj < ub)
    m.minimize(obj)
    sl = cp.CpSolver()
    sl.parameters.max_time_in_seconds = secs
    sl.parameters.num_workers = 3
    status = sl.solve(m)
    if status in [cp.OPTIMAL, cp.FEASIBLE]:
        sol = regenerate(y, sl)
        v = travel(sol)
        assert (
            v == [low + sl.value(j) for j in cost]
            and score(v) == round(sl.objective_value) < ub
        )
        return sl.status_name(status), score(v), sol
    assert status in [cp.INFEASIBLE, cp.UNKNOWN]
    return sl.status_name(status), ub, None


def run(ub=63, secs=90):
    assert ub == score(travel(data["candidate"])) == 63
    a = [rowsets(B, i, True) for i in range(8)]
    lo = max(b + (w & -w).bit_length() - 1 for b, w, rs, g in a)
    hi = min(b + w.bit_length() - 1 for b, w, rs, g in a)
    print("max team minimum, min team maximum", lo, hi, flush=True)
    assert (lo, hi) == (67890, 69194)
    # A minimum below lo is possible for one of the other seven teams.
    # For any vector with score < ub, (max-min)^2 <= (ub-1)/4.
    full = math.isqrt((ub - 1) // 4)
    stats = collections.Counter()
    for t in range(hi, lo - full - 1, -1):
        if ub == 0:
            break
        width = math.isqrt((ub - 1) // 4)
        if any(
            t + width < b or not (w >> max(t - b, 0)) & ((1 << (t + width - max(t, b) + 1)) - 1)
            for b, w, *_ in a
        ):
            continue
        if not any(t >= b and w >> (t - b) & 1 for b, w, *_ in a):
            continue
        flag, ub, sol = window(a, t, width, ub, secs)
        stats[flag] += 1
        if sol:
            print(
                json.dumps(dict(low=t, score=ub, km10=travel(sol), candidate=sol)), flush=True
            )
        if flag in ("FEASIBLE", "UNKNOWN") or sum(stats.values()) % 10 == 0:
            print(t, dict(stats), ub, flush=True)
    print("summary", dict(stats), ub, flush=True)
    assert not stats["UNKNOWN"] and not stats["FEASIBLE"]
    assert (
        ub == 63
        and sum(stats.values()) == 301
        and stats["pruned"] == 10
        and stats["INFEASIBLE"] == 291
    )
    print("A verified: no score below 63 for this home pattern.")


if __name__ == "__main__":
    run(*map(int, sys.argv[1:]))
