# SPDX-License-Identifier: MIT
"""Reconstruct the finite witness from the path graph, then check the diagram.

Run python -I -S crosscheck.py. Use --svg to emit the diagram as UTF-8.
All calculations here use integers. See the Lean project for the general theorems.
"""
import argparse
import hashlib
import json
import re
import sys
from itertools import product
from pathlib import Path

HERE = Path(__file__).resolve().parent
WORDS = range(8)
GROUPS = range(4)


def require(condition, why):
    if not condition:
        raise ValueError(why)


def parse(groups):
    require(len(groups) == 4 and all(groups), "Expected four nonempty groups")
    index = {}
    for i, group in enumerate(groups):
        for word, sign in group:
            require(type(word) is int and word in WORDS and word not in index, "Invalid word")
            require(type(sign) is int and sign in (-1, 1), "Invalid weight")
            index[word] = (i, sign)
    require(len(index) == 8, "Missing word")
    return index


def phase(x, y):
    return (-1) ** ((x & y).bit_count())


def transformed_path():
    # Three independent copies of the path a'--a--b--b'. Retain all four
    # input indices. Apply the unnormalised Hadamard at the two leaves.
    graph = {}
    for x, i, y, j in product(WORDS, repeat=4):
        edges = sum(
            ((i >> k) & 1) * ((x >> k) & 1)
            + ((x >> k) & 1) * ((y >> k) & 1)
            + ((y >> k) & 1) * ((j >> k) & 1)
            for k in range(3)
        )
        graph[x, i, y, j] = (-1) ** edges
    changed = {}
    for x, r, y, s in product(WORDS, repeat=4):
        total = sum(
            graph[x, i, y, j] * phase(i, r) * phase(j, s)
            for i, j in product(WORDS, repeat=2)
        )
        require(total == 64 * phase(x, y) * (x == r and y == s), "Leaf transform")
        changed[x, r, y, s] = total
    return changed


def contract(changed, rows, cols):
    result = dict.fromkeys(product(GROUPS, repeat=4), 0)
    for (x, r, y, s), val in changed.items():
        i, _ = rows[x]
        j, p = rows[r]
        u, _ = cols[y]
        v, q = cols[s]
        result[i, j, u, v] += p * q * val
    return result


def check_witness(rows, cols):
    changed = transformed_path()
    for (i, j, u, v), val in contract(changed, rows, cols).items():
        require(val == 64 * (i == j and u == v), f"Wrong output at {(i,j,u,v)}")
    broken = rows.copy()
    broken[1] = (rows[1][0], -rows[1][1])
    require(contract(changed, broken, cols)[2, 2, 0, 0] == 3 * 64, "Negative control")
    print("P4: checked 4096 transformed coefficients and 256 outputs. One wrong sign changes 1 to 3.")


def check_records(rows, cols):
    # Read compile-time evidence as data. Python never invokes the Lean toolchain.
    log = (HERE / "checks/lean-check.txt").read_text(encoding="utf-8")
    sources = {p.name: hashlib.sha256(p.read_bytes()).hexdigest()
               for p in (HERE / "lean").glob("*.lean")}
    saved = {path: sha for sha, path in re.findall(r"^([0-9a-f]{64})  (\w+\.lean)$", log, re.M)}
    require(sources == saved and len(saved) == 18, "Source differs from Lean build record")
    for name in ("ExactExtraction.three_copy_optimum", "Readable.eto_extraction_rate",
                 "Readable.unassisted_limit"):
        line = f"'{name}' depends on axioms: [propext, Classical.choice, Quot.sound]"
        require(line in log.splitlines(), f"Missing compilation record for {name}")
    replay = (HERE / "checks/kernel-replay.txt").read_text(encoding="utf-8")
    program = (HERE / "lean/ReplayProject.lean").read_text(encoding="utf-8")
    conclusions = program.partition("def conclusions")[2].partition("def main")[0]
    expected = set(re.findall(r"`([\w.]+\.[\w.]+)", conclusions))
    actual = set(re.findall(r"^Rechecked ([\w.]+)$", replay, re.M))
    require(expected == actual and len(actual) == 12, "Unexpected replay targets")
    # The witness, figure and the four literal vectors used in Lean must agree.
    src = (HERE / "lean/Optimum.lean").read_text(encoding="utf-8")
    for label, values in (("row", rows), ("col", cols)):
        for k, kind in enumerate(("Id", "Wt")):
            match = re.search(rf"^def {label}{kind} .* := !(\[.*\])$", src, re.M)
            require(match and json.loads(match[1]) == [values[i][k] for i in WORDS], label + kind)
    print("The witness matches Optimum.lean. Checked recorded hashes and 12 replay targets.")


def diagram(rows, cols):
    """Return a bilingual figure with the computed entries of the weighted blocks."""
    ink = "#16382a"
    svg = [
        '<svg xmlns="http://www.w3.org/2000/svg" width="960" height="490" '
        'viewBox="0 0 960 490" role="img" aria-labelledby="t d">',
        '<title id="t">Signed block sums · 带权分组求和</title>',
        '<desc id="d">Each of the sixteen outlined blocks in the weighted Walsh '
        'matrix sums to one. 每个粗框里的数相加都等于一。</desc>',
        '<rect width="960" height="490" rx="18" fill="#f8f7ef"/>',
        '<g font-family="Arial, Helvetica, sans-serif" text-anchor="middle">',
    ]

    def text(x, y, value, color=ink, size=20, weight=600):
        svg.append(f'<text x="{x}" y="{y}" font-size="{size}" fill="{color}" '
                   f'font-weight="{weight}">{value}</text>')

    def grid(x, y, order_x, order_y, step, entry, rules):
        n = len(order_x)
        for i in range(n):
            p = step // 2 + i * step
            text(x + p, y - 15, order_x[i], "#52675e", 17)
            text(x - 22, y + p + 6, order_y[i], "#52675e", 17)
        for i, a in enumerate(order_y):
            for j, b in enumerate(order_x):
                val = entry(a, b)
                require(val in (-1, 1), "Incorrect block sum")
                bg, fg = ("#dceee2", "#14563e") if val == 1 else ("#f8ddcc", "#963b19")
                if n == 4:
                    require(val == 1, "Incorrect target")
                    bg, fg = "#116447", "#ffffff"
                x0, y0 = x + j * step, y + i * step
                svg.append(f'<rect x="{x0}" y="{y0}" width="{step}" height="{step}" '
                           f'fill="{bg}" stroke="#f8f7ef" stroke-width="2"/>')
                label = ("+1" if val > 0 else "−1") if n == 8 else "1"
                text(x0 + step // 2, y0 + step // 2 + (7 if n == 8 else 10),
                     label, fg, 19 if n == 8 else 29)
        for k in rules:
            a, b = x + k * step, y + k * step
            svg.append(f'<path d="M{a} {y}v{step*n} M{x} {b}h{step*n}" stroke="{ink}" '
                       'stroke-linecap="square" stroke-width="2.4"/>')

    def signed(x, y):
        return rows[x][1] * phase(x, y) * cols[y][1]

    def block(i, j):
        return sum(signed(x, y) for x in rows for y in cols if (rows[x][0], cols[y][0]) == (i, j))

    for index in (rows, cols):
        require([sum(g == i for g, _ in index.values()) for i in GROUPS] == [1, 1, 3, 3],
                "Unexpected group sizes")
    grid(66, 72, list(cols), list(rows), 46, signed, (0, 1, 2, 5, 8))
    grid(636, 126, GROUPS, GROUPS, 65, block, ())
    text(250, 475, "8 × 8", size=21)
    text(766, 421, "4 × 4", size=21)
    text(521, 237, "Σ", size=36)
    svg.append('<path d="M472 257h96m-15 -13 15 13 -15 13" fill="none" '
               'stroke="#116447" stroke-width="4" stroke-linecap="round" stroke-linejoin="round"/>')
    svg.append("</g></svg>")
    return ("\n".join(svg) + "\n").encode("utf-8")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--svg", action="store_true", help="write the diagram to stdout")
    data = json.loads((HERE / "witness.json").read_text(encoding="utf-8"))
    rows, cols = parse(data["rows"]), parse(data["columns"])
    svg = diagram(rows, cols)
    if parser.parse_args().svg:
        sys.stdout.buffer.write(svg)
        return
    check_witness(rows, cols)
    check_records(rows, cols)
    require(svg == (HERE / "blocks.svg").read_bytes(), "Stale diagram")
    print("Recomputed all 16 block sums and the figure.")


if __name__ == "__main__":
    main()
