# SPDX-License-Identifier: MIT
"""Reconstruct the interactive examples from the released numeric witnesses."""

import json
import sys
from pathlib import Path

from base64 import b64encode
from itertools import permutations, product

O = Path(__file__).resolve().parents[1]


def get(name):
    return json.loads((O / "evidence" / (name + ".json")).read_text(encoding="utf8"))


def encode03():
    sys.path.insert(0, str(O))
    import verify

    F = get("03-clues")
    v = sorted(verify.geometry(6)[0], key=lambda a: (-a[0], a[1]))
    ix = [[v.index(tuple(p[k] for k in t)) for p in v] for t in permutations(range(3))]

    def orient(w, p):
        return bytes(w[i] for i in p)

    def tidy(w):
        w = list(w)
        for i, j in F["corner_indices"]:
            if w[i] > w[j]:
                w[i], w[j] = w[j], w[i]
        return bytes(w)

    # Potentials use natural vertex order. Park's notebook reads by descending
    # first coordinate, then by ascending second coordinate within a row.
    V, _, _, edges = verify.geometry(6)
    order = [V.index(vertex) for vertex in v]
    expected = set()
    reduced = set()
    for line in (O / "evidence/03-boards.jsonl").read_text(encoding="utf8").splitlines():
        u = json.loads(line)
        w = bytes(32 + u[a] - u[b] for a, b in edges)
        board = bytes(w[j] for j in order)
        for image in [board, bytes(64 - x for x in board)]:
            orbit = [orient(image, p) for p in ix]
            expected.update(orbit)
            reduced.add(min(map(tidy, orbit)))
    reps = sorted(reduced)
    assert len(reps) == 3222
    full = set()
    for w in reps:
        for p in ix:
            t = bytearray(orient(w, p))
            for on in range(8):
                z = t.copy()
                for k, (r, s) in enumerate(F["corner_indices"]):
                    if on >> k & 1:
                        z[r], z[s] = z[s], z[r]
                full.add(bytes(z))
    assert len(full) == 154656 and full == expected
    assert bytes(F["examples"]["5"][0]) in full and [tuple(z) for z in F["positions"]] == [
        v[k] for k in F["fixed"]
    ]
    return dict(
        boards=b64encode(b"".join(reps)).decode(),
        coords=v,
        trans=ix,
        twins=F["corner_indices"],
        fixed=F["fixed"],
        hard=F["examples"]["5"][0],
    )


def encode08():
    d = get("08")
    s = d["base"]
    S = set(map(tuple, s))
    pts = s + [list(v) for v in product(range(7), repeat=3) if v not in S]
    drop = {i for i in range(74) if 4612548035579216192 >> i & 1}
    lines = d["lines"]
    keep = set(range(74)) - drop
    pairs = [{x for x in row if x < 74} for row in lines]
    add = [
        i
        for i in range(74, 343)
        if all(len(t & keep) < 2 for row, t in zip(lines, pairs) if i in row)
    ]
    bad = [
        sorted([pts[k] for k in row if k in keep or k in add])
        for row in lines
        if len(set(row) & (keep | set(add))) > 2
    ]
    assert len(add) == 9 and len(bad) == 16
    return dict(
        base=s,
        remove=[pts[i] for i in sorted(drop)],
        insert=[pts[i] for i in add],
        bad=sorted(bad),
    )


def encode02():
    d = get("02")
    return dict(
        teams=d["teams"],
        values={
            k: {u: v[u] for u in ("adjacent", "km10", "t227", "t217")}
            for k, v in d["schedules"].items()
        },
    )


def produce():
    return json.dumps(
        dict(
            quant=get("01"),
            league=encode02(),
            magic=encode03(),
            cell=get("06"),
            cube=encode08(),
            torus=get("09"),
            tokens=get("10"),
        ),
        separators=(",", ":"),
        sort_keys=True,
    )
