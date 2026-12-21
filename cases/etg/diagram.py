# SPDX-License-Identifier: MIT
"""Draw the two labelled halves and their Euclidean three-point witness."""
import argparse
from math import sqrt
from pathlib import Path


def build():
    colors = {"A": "#037669", "B": "#b34d13", "C": "#39549d"}
    points = {"V": (39, 176), "U": (168, 176), "W": (242, 41),
              "X": (242, 311), "S": (305, 176)}
    ends = ("XS", "WS", "VW", "UX", "UV", "UW", "VX")
    letters = "AABBACCC"
    out = ['<svg xmlns="http://www.w3.org/2000/svg" width="1160" height="352" '
           'viewBox="0 0 1160 352" role="img" aria-labelledby="title desc">',
           '<title id="title">A cubic bridge and a maximizing placement</title>',
           '<desc id="desc">Two copies of a subdivided K4. On each half use the '
           'word AABBACCC, including the common bridge 7. Circles denote A, '
           'diamonds B and squares C. The Euclidean triangle has lengths '
           'AB = BC = 2/3 and AC = 8/9.</desc>',
           '<rect width="1160" height="352" fill="#f6f9fb" rx="16"/>',
           '<path d="M752 28V324" stroke="#c6d2dc" stroke-width="1.5"/>']

    def label(x, y, txt, size=20, color="#18354a"):
        out.append(f'<text x="{x:g}" y="{y:g}" font-family="Calibri,DejaVu Sans,sans-serif" '
                   f'fill="{color}" font-size="{size}" font-weight="bold" '
                   f'text-anchor="middle">{txt}</text>')

    def tile(x, y, c, txt, size=16):
        col = colors[c]
        attr = f'fill="{col}" stroke="#f6f9fb" stroke-width="2.5"'
        if c == "A":
            out.append(f'<circle cx="{x:g}" cy="{y:g}" r="{size+1}" {attr}/>')
        elif c == "B":
            a = size+5
            out.append(f'<path d="M{x:g} {y-a:g}l{a} {a} -{a} {a} -{a} -{a}Z" {attr}/>')
        else:
            out.append(f'<rect x="{x-size:g}" y="{y-size:g}" width="{2*size}" '
                       f'height="{2*size}" rx="4" {attr}/>')
        label(x, y+6.7, txt, 21, "#ffffff")

    for other in (False, True):
        pts = {name: (740-x if other else x, y) for name, (x, y) in points.items()}
        for index, (a, b) in enumerate(ends):
            x, y = pts[a]
            u, v = pts[b]
            out.append(f'<path d="M{x} {y}L{u} {v}" fill="none" stroke="{colors[letters[index]]}" '
                       'stroke-width="5" stroke-linecap="round"/>')
        for index, (a, b) in enumerate(ends):
            x, y = pts[a]
            u, v = pts[b]
            tile((x+u)/2, (y+v)/2, letters[index], str(index))
    out.append(f'<path d="M305 176H435" stroke="{colors["C"]}" stroke-width="5"/>')
    tile(370, 176, "C", "7")
    for x, y in points.values():
        for xx in (x, 740-x):
            out.append(f'<circle cx="{xx}" cy="{y}" r="8.5" fill="#142e41" '
                       'stroke="white" stroke-width="2"/>')
    height = 132*sqrt(5)/2
    out.append(f'<path d="M824 249L956 {249-height:.6f}L1088 249Z" '
               'stroke="#254458" fill="#e4eef2" stroke-width="4"/>')
    for x, y, t in [(824, 249, "A"), (956, 249-height, "B"), (1088, 249, "C")]:
        tile(x, y, t, t, 20)
    label(854, 157, "2/3", 25)
    label(1058, 157, "2/3", 25)
    label(956, 286, "8/9", 25)
    out.append("</svg>")
    return "\n".join(out)+"\n"


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--write", action="store_true")
    args = p.parse_args()
    path = Path(__file__).resolve().with_name("bridge.svg")
    data = build().encode("utf-8")
    if args.write:
        path.write_bytes(data)
    elif data != path.read_bytes():
        raise ValueError("diagram differs")
    else:
        print("Rebuilt the original graph and triangle diagram.")
