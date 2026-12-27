# SPDX-License-Identifier: MIT
"""Optional OR-Tools refutation of a better fixed-mask schedule without adjacent ordered repeats."""

from sports_A import B, core, cp, d, data, math, rowsets, score, sites, sys, travel
from sports_limits import fixed


def run(sec=240):
    u = score(travel(data["schedules"]["B"]["rounds"])) - 1
    assert u == 24896998
    hi = fixed(d, B, 2)[0]
    lo = fixed(d, B, 5)[1]
    assert (hi, lo) == (71664, 69194)
    # The two coordinates alone imply score >= 4*(LT-LG)^2.
    gap = math.isqrt(u // 4)
    budget = gap - hi + lo
    m, y = core(B, False)
    ds = []
    S = sites(B)
    for i in range(8):
        if i in (2, 5):
            _, _, rs, g = rowsets(B, i, False)
            rng = range(hi, hi + budget + 1) if i == 2 else range(lo - budget, lo + 1)
            rows = [row + (x,) for x in rng for row in g(x)]
            print("priced tuples", i, len(rows), flush=True)
            c = m.new_int_var(min(rng), max(rng), "")
            m.add_allowed_assignments([y[r, i] for r in rs] + [c], rows)
        else:
            # In isolation each host is visited three times. A pair of away visits a,b
            # saves d[a,i]+d[i,b]-d[a,b]. Subtract the two absent endpoint journeys.
            base = 3 * sum(d[i][v] + d[v][i] for v in range(8)) - d[i][S[0][i]]
            savings = []
            for r in range(41):
                if (r, i) not in y or (r + 1, i) not in y:
                    continue
                s = m.new_int_var(-10000, 20000, "")
                H = [j for j in range(8) if j == S[r][j]]
                J = [j for j in range(8) if j == S[r + 1][j]]
                m.add_allowed_assignments(
                    [y[r, i], y[r + 1, i], s],
                    [
                        (a, b, d[a][i] + d[i][b] - d[a][b] + int(r == 40) * d[b][i])
                        for a in H
                        for b in J
                        if a != b
                    ],
                )
                savings.append(s)
            if (41, i) in y and (40, i) not in y:
                s = m.new_int_var(0, 10000, "")
                m.add_allowed_assignments([y[41, i], s], [(h, d[h][i]) for h in range(8)])
                savings.append(s)
            # A better solution has all coordinates within the gap of LT and LG.
            c = m.new_int_var(hi - gap, lo + gap, "")
            m.add(c == base - sum(savings))
        ds.append(c)
    # 8*score = sum_i(8*d_i-total)^2. Split the LT,LG terms into gap and midpoint.
    total = sum(ds)
    res = 8 * u - 32 * (hi - lo) ** 2
    assert res >= 0

    def square(expr, cap):
        r = math.isqrt(cap)
        delta = m.new_int_var(-r, r, "")
        w = m.new_int_var(0, cap, "")
        m.add(delta == expr)
        m.add_multiplication_equality(w, [delta, delta])
        for j in range(-r, r + 1, 48):
            m.add(w >= 2 * j * delta - j * j)
        return w

    obj = [square(8 * v - total, res) for i, v in enumerate(ds) if i not in (2, 5)]
    obj.append(2 * square(4 * (ds[2] + ds[5]) - total, res // 2))
    z = m.new_int_var(hi - lo, gap, "")
    m.add(z == ds[2] - ds[5])
    w = m.new_int_var(32 * (hi - lo) ** 2, 32 * gap**2, "")
    m.add_allowed_assignments([z, w], [(r, 32 * r * r) for r in range(hi - lo, gap + 1)])
    m.add(sum(obj) + w <= 8 * u)
    solver = cp.CpSolver()
    solver.parameters.max_time_in_seconds = sec
    solver.parameters.num_workers = 4
    status = solver.solve(m)
    print(
        "B, better than",
        u + 1,
        solver.status_name(status),
        round(solver.wall_time, 3),
        "s",
        flush=True,
    )
    assert status == cp.INFEASIBLE


if __name__ == "__main__":
    run(*map(int, sys.argv[1:]))
