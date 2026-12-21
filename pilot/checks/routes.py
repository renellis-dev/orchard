# SPDX-License-Identifier: MIT
"""P004 and P006. Exact route and partition checks in tenths of a kilometre."""

import json
import sys
from functools import cache
from pathlib import Path


def check(name, expected):
    if not __debug__:
        raise RuntimeError("Remove -O")
    data = json.loads(
        (Path(__file__).resolve().parents[1] / f"data/{name}.json").read_text(encoding="utf8")
    )
    matrix = data["lower_triangle_dkm"]
    demand = data["demand"]
    n = len(matrix) - 1
    assert len(demand) == n + 1 and not demand[0]
    assert all(
        len(row) == i + 1 and row[-1] == 0 and min(row) >= 0 for i, row in enumerate(matrix)
    )

    def dist(i, j):
        return matrix[max(i, j)][min(i, j)]

    trips = len(data["original"])
    full = (1 << n) - 1

    def customers(mask):
        while mask:
            bit = mask & -mask
            yield bit.bit_length()
            mask ^= bit

    def verify(name):
        routes = data[name]
        assert len(routes) == trips
        assert sorted(i for r in routes for i in r[1:-1]) == list(range(1, n + 1))
        assert all(
            len(r) > 2 and r[0] == r[-1] == 0 and sum(demand[i] for i in r) <= data["capacity"]
            for r in routes
        )
        return sum(dist(a, b) for r in routes for a, b in zip(r, r[1:]))

    def groups(key):
        return sorted(sum(1 << (i - 1) for i in r[1:-1]) for r in data[key])

    assert groups("original") == groups("within_groups")
    observed = tuple(map(verify, ("original", "within_groups", "alternative")))
    assert observed == expected

    @cache
    def path(mask, last):
        before = mask ^ (1 << (last - 1))
        if not before:
            return dist(0, last)
        return min(path(before, i) + dist(i, last) for i in customers(before))

    @cache
    def tour(mask):
        if sum(demand[i] for i in customers(mask)) > data["capacity"]:
            return float("inf")
        return min(path(mask, i) + dist(i, 0) for i in customers(mask))

    @cache
    def split(mask, count):
        if mask.bit_count() < count:
            return float("inf")
        if count == 1:
            return tour(mask)
        # Anchor the smallest remaining customer in the next trip to break label symmetry.
        anchor = mask & -mask
        part = mask
        best = float("inf")
        while part:
            if part & anchor and tour(part) < best:
                best = min(best, tour(part) + split(mask ^ part, count - 1))
            part = (part - 1) & mask
        return best

    fixed = sum(tour(s) for s in groups("original"))
    assert fixed == expected[1] and split(full, trips) == expected[2]
    print(
        f"{name}  {trips} closed trip(s), original / same groups / reallocated (km):",
        *[v / 10 for v in observed],
    )


if __name__ == "__main__":
    options = {"garut": (1563, 1503, 1480), "eggs": (511, 497, 497)}
    requested = sys.argv[1:] or list(options)
    for item in requested:
        check(item, options[item])
