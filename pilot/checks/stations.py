# SPDX-License-Identifier: MIT
"""P008. Shortest path through precedence-closed subsets for 17 tasks."""

import json
from functools import cache
from pathlib import Path


def minimum(work, cycle, scale):
    duration = [v * scale for v in work["duration"]]
    demand = [sum(1 << (i - 1) for i in parents) for parents in work["pred"]]
    eligible = list(map(set, work["eligible"]))
    n = len(duration)
    assert n == len(demand) == len(eligible) == 17
    # Even the three shortest tasks exceed the cycle time. Enumerate singletons
    # and pairs in precedence order, permitting both operations in one station.
    assert sum(sorted(duration)[:3]) > cycle * 100
    assert max(duration) <= cycle * 100 and all(eligible)
    all_done = (1 << n) - 1

    @cache
    def remaining(done):
        if done == all_done:
            return 0
        best = n + 1
        for i, req in enumerate(demand):
            bit = 1 << i
            if done & bit or req & ~done:
                continue
            next_mask = done | bit
            best = min(best, 1 + remaining(next_mask))
            for j, other in enumerate(demand):
                if next_mask & (1 << j) or other & ~next_mask:
                    continue
                if duration[i] + duration[j] <= cycle * 100 and eligible[i] & eligible[j]:
                    best = min(best, 1 + remaining(next_mask | (1 << j)))
        return best

    return remaining(0)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Remove -O")
    data = json.loads(
        (Path(__file__).resolve().parents[1] / "data/stations.json").read_text(encoding="utf8")
    )
    scenarios = data["cycle_scale_best"]
    assert {(t, s) for t, s, _ in scenarios} == {
        (t, s) for t in (180, 200, 220) for s in (95, 100, 105)
    }
    values = [minimum(data["work"], t, s) for t, s, _ in scenarios]
    assert values == [v for t, s, v in scenarios] == [15, 15, 16, 14, 15, 15, 12, 13, 15]
    print("P008  Exact minima match reported integer programs in all nine scenarios:", values)
