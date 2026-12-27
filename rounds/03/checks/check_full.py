# SPDX-License-Identifier: MIT
"""Compare two fresh exhaustive traversals to the local certificates."""

import json
import sys
from collections import Counter
from pathlib import Path

if not __debug__:
    raise SystemExit("Do not use -O")
E = Path(__file__).resolve().parents[1] / "evidence"


def load(p):
    return json.loads(p.read_text(encoding="utf8"))


def rows(p):
    return [json.loads(t) for t in p.read_text(encoding="utf-8-sig").splitlines()]


def main(case, store):
    d = Path(store)
    if case == "3":
        evidence = load(E / "03.json")
        counts = evidence["counts"]
        assert set(counts) == {f"{z}-{u}" for z in range(1, 32) for u in range((z + 1) // 2)}
        allrows = []
        nodes = n = corner = 0
        for tag, k in counts.items():
            rec = load(d / "counts" / (tag + ".json"))
            vals = rows(d / "witnesses" / (tag + ".txt"))
            assert (rec["t"], rec["b"]) == tuple(map(int, tag.split("-")))
            assert k == rec["count"] == len(vals)
            assert all(
                len(v) == 18 and v[0] == 0 and v[6] == rec["t"] - rec["b"] and v[12] == rec["t"]
                for v in vals
            )
            allrows.extend(map(tuple, vals))
            nodes += rec["nodes"]
            n += k
            if rec["b"] == 0:
                corner += k
        assert nodes == evidence["nodes"] == 22135036960
        assert (n, corner, 2 * n - corner) == (14792, 3808, 25776)
        assert Counter(allrows) == Counter(map(tuple, rows(E / "03-boards.jsonl")))
        print(
            f"03 FULL PASS: 256 groups, {nodes} nodes, {n} solutions, {2 * n - corner} classes."
        )
    elif case == "export":
        (d / "lines.json").write_text(json.dumps(load(E / "08.json")["lines"]), encoding="utf8")
    elif case == "8":
        a = rows(d / "trade.jsonl")
        ref = load(E / "trade.json")
        assert len(a) == len(ref) == 12
        for i, (s, v) in enumerate(zip(a, ref), 1):
            assert s["r"] == v["r"] == len(s["visits"]) == i and s["change"] == v["change"] == 0
            assert not s["hit"] and not v["hit"] and s["visits"] == v["visits"]
            assert s["maskOut"] == s["proof"] == None
        print("08 FULL PASS: no distinct 74-set in any of 12 neighborhoods.")
    else:
        raise ValueError(case)


if __name__ == "__main__":
    main(*sys.argv[1:])
