# SPDX-License-Identifier: MIT
"""P003. Disjoint row supports certify a lower bound without a solver."""

import json
from itertools import combinations, product
from pathlib import Path


def main():
    if not __debug__:
        raise RuntimeError("Remove -O")
    data = json.loads(
        (Path(__file__).resolve().parents[1] / "data/ibera.json").read_text(encoding="utf8")
    )
    rows = {k: set(v) for k, v in data["cells_by_species"].items()}
    assert len(rows) == 44 and set.union(*rows.values()) <= set(range(1, 29))

    def missed(cells):
        return {k for k, v in rows.items() if v.isdisjoint(cells)}

    choices = data["table_3c_s"]
    assert len({frozenset(c) for c in choices}) == 8
    assert all(len(set(c)) == 5 and missed(c) == {"Rhinella bergi"} for c in choices)
    witness = [rows[k] for k in data["disjoint"]]
    assert len(witness) == 6 and all(a.isdisjoint(b) for a, b in combinations(witness, 2))
    # Every six-cell cover chooses exactly one from each disjoint row.
    covers = [c for c in product(*witness) if not missed(c)]
    assert len(covers) == 16
    print("P003  Each listed five-cell choice covers 43/44 rows. Minimum 6 cells, 16 covers.")


if __name__ == "__main__":
    main()
