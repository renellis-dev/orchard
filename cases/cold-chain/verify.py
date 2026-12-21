# SPDX-License-Identifier: MIT
"""P021. Reproduce two incompatible rankings of the same cold-chain site sets."""

import itertools
import json
from pathlib import Path


def main():
    if not __debug__:
        raise RuntimeError("Remove -O to enable checks.")
    data = json.loads(Path(__file__).with_name("inputs.json").read_text(encoding="utf-8"))
    value = data["litres"]
    letters = sorted(value)
    assert len(letters) == 20 and data["max_sites"] == 7
    assert set(data["within_3_km"]) == set(letters)
    masks = {u: 1 << i for i, u in enumerate(letters)}
    by_site = {
        s: sum(masks[u] for u, row in data["within_3_km"].items() if s in row) for s in letters
    }
    full = (1 << len(letters)) - 1
    assert all(v > 0 for v in value.values())
    total = sum(value.values())

    def score(sites):
        served = 0
        for s in sites:
            served |= by_site[s]
        return sum(value[s] for s in sites), served

    def describe(sites):
        direct, served = score(sites)
        missed = "".join(i for i in letters if not served & masks[i])
        covered = total - sum(value[u] for u in missed)
        print(
            f"{sites}   selected {direct:>5} L   covered {covered:>5} L   missed {missed or 'none'}"
        )
        return direct, covered, missed

    eligible = 0
    feasible = []
    all_sets = []
    for n in range(data["max_sites"] + 1):
        for sites in itertools.combinations(letters, n):
            volume, served = score(sites)
            eligible += 1
            outcome = (volume, "".join(sites))
            all_sets.append(outcome)
            if served == full:
                feasible.append(outcome)
    assert eligible == 137980 and len(feasible) == 14451
    assert min(len(s) for v, s in feasible) == 4
    assert sum(len(s) == 4 for v, s in feasible) == 20
    ref = data["reference"]
    for results, expected in ((all_sets, "ABCENOR"), (feasible, ref)):
        best = max(v for v, s in results)
        assert [s for v, s in results if v == best] == [expected]
    assert describe(ref) == (12179, 16597, "")
    assert describe("ABCENOR") == (13084, 15938, "HIJK")
    print(f"P021  {eligible} site sets. Reject the apparent 905 L gain under full coverage.")


if __name__ == "__main__":
    main()
