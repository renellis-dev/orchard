# SPDX-License-Identifier: MIT
"""Build a max-flow witness for the published YRD tables at a specified BLM.
Standard library only. Emit JSON to stdout or a previously nonexistent file.
This is the printed cost + boundary subproblem, not a run of Marxan.
"""

import argparse
import csv
import hashlib
import json
import sys
from collections import deque
from decimal import Decimal
from pathlib import Path

ROOT = Path(__file__).resolve().parent
DATA = ROOT / "data"
DIGEST = "10247edfd86bcadf1ccc3a5011babf127d0a729bb1fcd9acf01e204812d4d31f"
SCALE = 10**9


def units(value):
    n = Decimal(value) * SCALE
    if n != int(n) or n < 0:
        raise ValueError(value)
    return int(n)


def table(name):
    content = (DATA / (name + ".dat")).read_bytes()
    if (
        hashlib.sha256(content).hexdigest()
        != (
            {
                "pu": "1027fdd547aad7668a3eb86d9aa31351dbf56e712f0b34b7f632e88089fbb5a0",
                "bound": "c3a5a955fa90aa8bf8700b82f08f6c8f11b1a7d04c6d0ef62613d8720eace146",
            }
        )[name]
    ):
        raise ValueError("Input mismatch")
    return csv.DictReader(content.decode("ascii").splitlines())


class Network:
    """Dinic with signed net flow on symmetric arcs."""

    def __init__(self, size):
        self.graph = [[] for _ in range(size)]
        self.edges = []

    def add(self, i, j, capacity, reverse=0):
        forward = [j, capacity, None]
        backward = [i, reverse, forward]
        forward[2] = backward
        self.graph[i].append(forward)
        self.graph[j].append(backward)
        self.edges.append((i, j, capacity, forward))

    def distances(self, source):
        dist = {source: 0}
        queue = deque([source])
        while queue:
            u = queue.popleft()
            for v, remaining, _ in self.graph[u]:
                if remaining and v not in dist:
                    dist[v] = dist[u] + 1
                    queue.append(v)
        return dist

    def maximum(self, source, sink):
        def augment(node, amount):
            if node == sink:
                return amount
            while ptr[node] < len(self.graph[node]):
                edge = self.graph[node][ptr[node]]
                dest, room, rev = edge
                if room and dist.get(dest) == dist[node] + 1:
                    sent = augment(dest, min(room, amount))
                    if sent:
                        edge[1] -= sent
                        rev[1] += sent
                        return sent
                ptr[node] += 1
            return 0

        value = 0
        while True:
            dist = self.distances(source)
            if sink not in dist:
                return value, sorted(set(dist) - {source})
            ptr = [0] * len(self.graph)
            while sent := augment(source, 10**30):
                value += sent


def solve(blm):
    numer, denom = Decimal(blm).as_integer_ratio()
    units_by_id = {int(r["id"]): r for r in table("pu")}
    sink = len(units_by_id) + 1
    net = Network(sink + 1)
    unary = {i: denom * units(r["cost"]) for i, r in units_by_id.items()}
    for row in table("bound"):
        i, j = int(row["id1"]), int(row["id2"])
        w = numer * units(row["boundary"])
        if i == j:
            unary[i] += w
        else:
            net.add(i, j, w, w)
    # Selecting every unit costs sum(unary), strictly less than cutting a lock.
    lock_capacity = sum(unary.values()) + 1
    for i, weight in unary.items():
        net.add(i, sink, weight)
    for i, r in units_by_id.items():
        if r["status"] == "2":
            net.add(0, i, lock_capacity)
    value, selected = net.maximum(0, sink)
    witness = [[i, j, c - arc[1]] for i, j, c, arc in net.edges if c != arc[1]]
    result = dict(
        sha256=DIGEST,
        scale=SCALE * denom,
        source=0,
        sink=sink,
        flow=witness,
        value=value,
        selected=selected,
    )
    if blm != "1":
        result["blm"] = blm
    return result


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--blm", choices=["0.1", "1", "100"], default="1")
    parser.add_argument("--new-file", type=Path)
    args = parser.parse_args()
    sys.setrecursionlimit(20000)
    content = json.dumps(solve(args.blm), separators=(",", ":")) + "\n"
    if args.new_file:
        args.new_file.parent.mkdir(exist_ok=True, parents=True)
        with args.new_file.open("x", encoding="ascii", newline="\n") as out:
            out.write(content)
    else:
        sys.stdout.write(content)
