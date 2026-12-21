# SPDX-License-Identifier: MIT
"""YRD audit. Read four tables from the public deposit and a flow witness. No imports from solve.py.
Validates the conditional model only, without calling Marxan or any optimizer.
Python 3.10+. Do not disable assertions.
"""

import argparse
import copy
import hashlib
import itertools
import json
import math
import zipfile
from collections import Counter, defaultdict
from pathlib import Path

if not __debug__:
    raise RuntimeError("Assertions required. Remove -O.")
ROOT = Path(__file__).resolve().parent
DATA = ROOT / "data"
CERT = ROOT / "certificates/flow.json"
CASES = {"0.1": (1, 10, 27 * 2**224), "1": (1, 1, 3 * 2**226), "100": (100, 1, 3 * 2**226)}
EXPECTED = "10247edfd86bcadf1ccc3a5011babf127d0a729bb1fcd9acf01e204812d4d31f"
HASHES = {
    "pu": "1027fdd547aad7668a3eb86d9aa31351dbf56e712f0b34b7f632e88089fbb5a0",
    "bound": "c3a5a955fa90aa8bf8700b82f08f6c8f11b1a7d04c6d0ef62613d8720eace146",
    "puvspr": "c78d1367361f90174cd9af7d6d68682a3a2a8e38e998f1f423eea6edd138865a",
    "spec": "4f4855fb40ffc0e43a2fd06695162a40e7421e8f4003e3a58ca27e8ee3f155b4",
}
Q = 1_000_000_000


def fixed(x):
    whole, _, frac = x.partition(".")
    assert whole.isdigit() and len(frac) <= 9
    return int(whole) * Q + int(frac.ljust(9, "0"))


def exact(x):
    return f"{x // Q}.{x % Q:09d}"


def walk(start, graph):
    seen = {start}
    stack = [start]
    while stack:
        for nxt in graph[stack.pop()]:
            if nxt not in seen:
                seen.add(nxt)
                stack.append(nxt)
    return seen


def read_input(source_zip=None):
    meta = json.loads((DATA / "archive.json").read_text(encoding="utf-8"))
    assert meta["zip_sha256"] == EXPECTED and meta["member_sha256"] == HASHES
    for name, digest in HASHES.items():
        assert hashlib.sha256((DATA / (name + ".dat")).read_bytes()).hexdigest() == digest
    opts = meta["configuration_excerpt"]
    for key, val in [
        ("NUMREPS", "10"),
        ("BLM", "1"),
        ("PROP", "0.5"),
        ("NUMITNS", "1000000"),
        ("SPECNAME", "spec.dat"),
    ]:
        assert opts[key] == val
    if source_zip is not None:
        assert hashlib.sha256(source_zip.read_bytes()).hexdigest() == EXPECTED
        with zipfile.ZipFile(source_zip) as z:
            for name in HASHES:
                assert (
                    z.read("MarxanData/input/" + name + ".dat")
                    == (DATA / (name + ".dat")).read_bytes()
                )
            full = z.read("MarxanData/input.dat")
            assert hashlib.sha256(full).hexdigest() == meta["input_dat_sha256"]
            entries = [
                line.split() for line in full.decode("ascii").splitlines() if line.strip()
            ]
            for key, value in opts.items():
                assert [e for e in entries if e[0] == key] == [[key, value]]
        print("Zenodo archive matches all four tables and the selected configuration fields.")

    def lines(name):
        return [
            r for r in (DATA / (name + ".dat")).read_text(encoding="ascii").splitlines() if r
        ]

    # These are literal quotes around each entire line in the archive.
    assert lines("spec") == ['"id,prop,spf"', '"1,0.6,1"', '"2,0.6,1"', '"3,0.6,1"']

    def rows(name, header):
        data = lines(name)
        assert data[0] == header
        return (s.split(",") for s in data[1:])

    price, mandatory, edge, benefit = {}, set(), {}, {}
    for raw, cost, status in rows("pu", "id,cost,status"):
        u = int(raw)
        assert u not in price and status in {"0", "2"}
        price[u] = fixed(cost)
        if status == "2":
            mandatory.add(u)
    assert set(price) == set(range(1, 16942)) and len(mandatory) == 3813
    for raw, raw2, weight in rows("bound", "id1,id2,boundary"):
        u, v = int(raw), int(raw2)
        assert u in price and v in price and u <= v and (u, v) not in edge
        edge[u, v] = fixed(weight)
    for feat, raw, amt in rows("puvspr", "species,id,amount"):
        k, u = int(feat), int(raw)
        assert k in (1, 2, 3) and u in price and (k, u) not in benefit
        benefit[k, u] = fixed(amt)
    assert len(edge) == 36312 and len(benefit) == 45449
    return price, mandatory, edge, benefit


def inspect(cert, data):
    price, locked, edge, benefit = data
    ids = set(price)
    start, end = 0, 16942
    n, d0, _ = CASES[cert.get("blm", "1")]
    assert (cert["source"], cert["sink"], cert["scale"], cert["sha256"]) == (
        start,
        end,
        Q * d0,
        EXPECTED,
    )
    unary = {i: d0 * price[i] + n * edge.get((i, i), 0) for i in ids}
    arcs = {(i, j): (n * w, n * w) for (i, j), w in edge.items() if i != j}
    arcs.update({(i, end): (unary[i], 0) for i in ids})
    big = sum(unary.values()) + 1
    arcs.update({(start, i): (big, 0) for i in locked})

    flux = {}
    for i, j, f in cert["flow"]:
        assert all(type(x) is int for x in (i, j, f))
        assert (i, j) in arcs and (i, j) not in flux and f
        flux[i, j] = f
    balance = Counter()
    forward, backward = defaultdict(set), defaultdict(set)
    for (i, j), (c, d) in arcs.items():
        f = flux.get((i, j), 0)
        assert -d <= f <= c, "Capacity"
        balance[i] -= f
        balance[j] += f
        if f < c:
            forward[i].add(j)
            backward[j].add(i)
        if -f < d:
            forward[j].add(i)
            backward[i].add(j)
    assert all(balance[i] == 0 for i in ids), "Conservation"
    assert balance[end] == -balance[start] == cert["value"]
    low = walk(start, forward) - {start}
    high = ids - walk(end, backward)
    assert locked <= low <= high <= ids and cert["selected"] == sorted(low)
    return low, high, forward, balance[end]


def analyze(cert, data):
    price, locked, edge, benefit = data
    blm = cert.get("blm", "1")
    num, den, count = CASES[blm]
    low, high, adj, optimum = inspect(cert, data)
    ids = set(price)

    def report(name, group):
        cost = sum(price[u] for u in group)
        border = sum(
            w
            for (i, j), w in edge.items()
            if (i == j and i in group) or ((i in group) != (j in group))
        )
        covered = [
            sum(v for (k, u), v in benefit.items() if k == j and u in group) for j in (1, 2, 3)
        ]
        ratios = [f"{100 * x / t:.6f}%" for x, t in zip(covered, totals)]
        print(name, len(group), exact(cost), exact(border), " ".join(ratios))
        return den * cost + num * border, covered

    totals = [sum(v for (k, u), v in benefit.items() if k == j) for j in (1, 2, 3)]
    print("group  count  cost  boundary  feature1  feature2  feature3")
    _, locked_amounts = report("locked", locked)
    assert all(5 * a >= t for a, t in zip(locked_amounts, totals))
    value_a, _ = report("minimum set", low)
    value_b, max_amounts = report("maximum set", high)
    assert value_a == value_b == optimum, "Cut cost does not match feasible flow"
    assert 10 * max_amounts[2] < 3 * totals[2]
    assert optimum % den == 0
    print("Certified minimum at 10% and 20%, BLM=" + blm + ":", exact(optimum // den))
    unlinked = ids - locked - {i for pair in edge for i in pair}
    flat = {i for i in unlinked if not price[i]}
    assert flat <= high - low and len(flat) == 215
    assert all(benefit.get((k, i), 0) > 0 for i in flat for k in (1, 2))
    assert sum(benefit.get((3, i), 0) > 0 for i in flat) == 44
    assert 14947 in flat
    assert [benefit[k, 14947] for k in range(1, 4)] == [7391999960, 29999849140, 4167800039]
    report("isolated zero-price", flat)

    # The minimum cuts are precisely the source sets closed under residual arcs.
    # Partition the optional vertices by undirected adjacency. No choices in
    # different components can constrain one another. Count by direct enumeration.
    optional = high - low
    nbr = defaultdict(set)
    # Cross-check closure against direct changes in the *original* objective.
    # With the minimum set fixed, an edge to it is saved when we add the
    # optional endpoint. An edge to a permanently absent unit is incurred.
    delta = {i: den * price[i] for i in optional}
    pairs = defaultdict(list)
    for (i, j), weight in edge.items():
        if i in optional and j in optional and i != j:
            nbr[i].add(j)
            nbr[j].add(i)
            pairs[i].append((j, num * weight))
        elif i in optional:
            delta[i] += num * weight * (-1 if j in low else 1)
        elif j in optional:
            delta[j] += num * weight * (-1 if i in low else 1)
    remaining, counts = optional.copy(), Counter()
    while remaining:
        part = walk(min(remaining), nbr)
        remaining -= part
        assert len(part) <= 9
        ways = 0
        for bits in itertools.product((0, 1), repeat=len(part)):
            chosen = {i for i, b in zip(sorted(part), bits) if b}
            change = sum(delta[i] for i in chosen)
            change += sum(
                w for i in part for j, w in pairs[i] if (i in chosen) != (j in chosen)
            )
            closed = all(adj[i] - low <= chosen for i in chosen)
            assert change >= 0 and (change == 0) == closed
            if closed:
                ways += 1
        counts[len(part), ways] += 1
    total = math.prod(n**freq for (_, n), freq in counts.items())
    print("optional units", len(optional), "components (size, ways):", dict(counts))
    print("distinct minimum sets", total)
    assert total == count
    expected = {
        "0.1": (3890, 4127, 4590042871002610),
        "1": (3898, 4133, 1628360500153447),
        "100": (3906, 4141, 130175742600033097),
    }
    assert (len(low), len(high), optimum) == expected[blm]
    return low, high, flat


def self_test(cert, data):
    for mode in ("value", "flow", "repeat", "selection", "scale", "source data"):
        bad = copy.deepcopy(cert)
        if mode == "value":
            bad["value"] += 1
        elif mode == "flow":
            bad["flow"][0][2] += 1
        elif mode == "repeat":
            bad["flow"].append(bad["flow"][0])
        elif mode == "selection":
            bad["selected"].pop()
        elif mode == "scale":
            bad["scale"] //= 10
        else:
            bad["sha256"] = "0" * 64
        try:
            inspect(bad, data)
        except AssertionError:
            continue
        raise ValueError("Corrupted certificate accepted: " + mode)
    print("Six deliberately invalid witnesses rejected.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "--certificate", type=Path, help="By default verify all three saved flows"
    )
    parser.add_argument("--self-test", action="store_true")
    parser.add_argument(
        "--new-table", type=Path, help="Create a new CSV of membership in each set"
    )
    parser.add_argument(
        "--source-zip", type=Path, help="Also compare the records to a copy of the Zenodo ZIP"
    )
    args = parser.parse_args()
    inputs = read_input(args.source_zip)
    if args.new_table and not args.certificate:
        parser.error("--new-table needs a single --certificate")
    cases = (
        [(None, args.certificate)]
        if args.certificate
        else [
            ("0.1", CERT.with_name("flow10.json")),
            ("100", CERT.with_name("flow20.json")),
            ("1", CERT),
        ]
    )
    for expected_blm, path in cases:
        witness = json.loads(path.read_text(encoding="ascii"))
        assert expected_blm is None or witness.get("blm", "1") == expected_blm
        small, large, zero = analyze(witness, inputs)
        if expected_blm:
            listed = path.with_name(
                path.name.replace("flow", "membership").replace(".json", ".csv")
            )
            entries = listed.read_text(encoding="ascii").splitlines()
            assert entries[0] == "id,locked,minimal_optimum,maximal_optimum,isolated_zero_cost"
            assert entries[1:] == [
                f"{i},{int(i in inputs[1])},{int(i in small)},1,{int(i in zero)}"
                for i in sorted(large)
            ]
        if args.self_test:
            self_test(witness, inputs)
    if args.new_table:
        with args.new_table.open("x", encoding="ascii", newline="\n") as f:
            f.write("id,locked,minimal_optimum,maximal_optimum,isolated_zero_cost\n")
            for i in sorted(large):
                f.write(f"{i},{int(i in inputs[1])},{int(i in small)},1,{int(i in zero)}\n")
