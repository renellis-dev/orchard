# SPDX-License-Identifier: MIT
"""P001. A tour is an upper bound. A tree of integer dual bounds rules out shorter tours."""

import itertools
import json
from decimal import Decimal, localcontext
from pathlib import Path

DATA = Path(__file__).resolve().parents[1] / "data"


def require(ok, reason):
    if not ok:
        raise ValueError(reason)


def check(doc):
    n = 30
    scale = int(doc["scale"])
    e = list(itertools.combinations(range(n), 2))
    floor = list(map(int, doc["distance_floors"]))
    require(scale == 10**20 and len(floor) == len(e) and min(floor) > 0, "edge intervals")
    route = [x - 1 for x in doc["cycle_1based"]]
    require(
        len(route) == n + 1 and sorted(route[:-1]) == list(range(n)) and route[-1] == route[0],
        "invalid tour",
    )
    chosen = {e.index(tuple(sorted((a, b)))) for a, b in zip(route, route[1:])}
    require(chosen == set(doc["candidate_edges"]) and len(chosen) == n, "wrong edge set")
    ub = sum(floor[j] + 1 for j in chosen)
    proof = doc["proof"]
    require(ub == int(proof["excluded_upper"]), "wrong upper")
    # For an alternative undirected Hamilton cycle at least two non-tour
    # edges are necessary: replacing just one cannot preserve all degrees.
    cuts = [set(range(len(e))) - chosen]
    for side in proof["cutsets"]:
        S = set(side)
        require(S and S < set(range(n)), "empty or invalid shore")
        cuts.append({j for j, (a, b) in enumerate(e) if (a in S) != (b in S)})
    bounds = []

    def visit(obj, fixed):
        if "split" in obj:
            j = obj["split"]
            require(j in range(len(e)) and j not in fixed, "invalid branch")
            visit(obj["zero"], {**fixed, j: 0})
            visit(obj["one"], {**fixed, j: 1})
            return
        Y = list(map(int, obj["Y"]))
        require(len(Y) == n, "wrong degree multiplier count")
        # If x is any other tour satisfying the branch,
        # sum floor_e*x_e >= 2*(sum Y + sum U) + sum reduced_e*x_e,
        # because every cut is used >=2 times and every degree is exactly 2.
        base = 2 * sum(Y)
        reduced = [c - Y[i] - Y[j] for c, (i, j) in zip(floor, e)]
        for k, value in obj["U"]:
            u = int(value)
            require(u >= 0 and k in range(len(cuts)), "invalid cut multiplier")
            base += 2 * u
            for j in cuts[k]:
                reduced[j] -= u
        lower = base + sum(v * fixed.get(j, int(v < 0)) for j, v in enumerate(reduced))
        require(lower == int(obj["bound"]) and lower > ub, "unproved leaf")
        bounds.append(lower)

    visit(proof["tree"], {})
    with localcontext() as context:
        context.prec = 52

        def show(t):
            return str(Decimal(t) / scale)

        return dict(
            leaves=len(bounds),
            cycle=doc["cycle_1based"],
            length_lower=show(ub - n),
            length_upper=show(ub),
            all_other_undirected_tours_lower=show(min(bounds)),
            margin_lb=show(min(bounds) - ub),
            unique_mod_cyclic_shift_and_reversal=True,
        )


if __name__ == "__main__":
    data = json.loads((DATA / "apple.json").read_text(encoding="utf8"))
    result = check(data)
    edges = dict(
        zip(
            itertools.combinations(range(1, 31), 2),
            map(int, data["distance_floors"]),
            strict=True,
        )
    )
    totals = []
    for tour in data["figure8"].values():
        require(sorted(tour) == list(range(1, 31)), "figure route")
        totals.append(
            sum(edges[tuple(sorted(pair))] for pair in zip(tour, tour[1:] + tour[:1]))
            / int(data["scale"])
        )
    require(
        round(min(totals), 6) == 865.549119
        and round(float(result["length_upper"]), 6) == 853.884515,
        "length reference",
    )
    print(
        f"P001  {result['leaves']} proof leaves. Optimum {float(result['length_upper']):.6f} on the 30-site table. Shortest figure route {min(totals):.6f}."
    )
