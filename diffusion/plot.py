# SPDX-License-Identifier: MIT
"""Render the two GitHub figures deterministically from the public event table."""
import argparse
import csv
from datetime import date
from html import escape
from pathlib import Path
from statistics import median

HERE = Path(__file__).resolve().parent
PAPER, INK, GREEN, ORANGE = "#f8f7ef", "#172f2a", "#116447", "#ba4d20"
CUTOFF = date(2025, 12, 31)
FIRST = date(2008, 1, 1)


def x(d):
    return round(210 + 724 * (d - FIRST).days / (CUTOFF - FIRST).days, 2)


def figure(zh):
    def loc(en, cn):
        return cn if zh else en

    with (HERE / "data/astronomy.csv").open(encoding="utf-8-sig", newline="") as f:
        rows = sorted(csv.DictReader(f), key=lambda r: r["broad_date"])
    gaps = [int(r["gap_days"]) for r in rows if r["gap_days"]]
    title = loc("When a search first finds an astronomy application", "两种检索各自能找到多早的天文应用？")
    note = loc(f"Median gap across {len(gaps)} pairs   {median(gaps):,} days",
               f"{len(gaps)} 组配对的中位差   {median(gaps):,} 天")
    svg = [
        '<svg xmlns="http://www.w3.org/2000/svg" width="1120" height="548" '
        'viewBox="0 0 1120 548" role="img" aria-labelledby="title desc">',
        f'<title id="title">{title}</title><desc id="desc">{note}</desc>',
        f'<rect width="1120" height="548" rx="18" fill="{PAPER}"/>',
        '<g font-family="Arial, Helvetica, Noto Sans CJK SC, Microsoft YaHei, sans-serif">',
    ]

    def text(a, b, label, size=21, color=INK, align="start", weight=500):
        svg.append(f'<text x="{a}" y="{b}" font-size="{size}" fill="{color}" '
                   f'text-anchor="{align}" font-weight="{weight}">{escape(str(label))}</text>')

    def start(a, b):
        svg.append(f'<circle cx="{a}" cy="{b}" r="8.5" fill="{GREEN}"/>')

    def end(a, b):
        svg.append(f'<rect x="{round(a-7, 2)}" y="{b-7}" width="14" height="14" fill="{ORANGE}"/>')

    text(32, 45, title, 29, weight=700)
    start(42, 84)
    text(62, 91, loc("Title or abstract", "题名或摘要"))
    end(280, 84)
    text(301, 91, loc("Title only", "仅查题名"))
    text(1087, 91, note, 23, GREEN, "end", 700)
    for year in range(2008, 2027, 3):
        pos = x(date(year, 1, 1))
        text(pos, 134, year, 18, "#49625b", "middle")
        svg.append(f'<path d="M{pos} 148 V487" stroke="#cdd8ce" stroke-width="1.2"/>')
    text(1087, 134, loc("Gap (days)", "相差天数"), 18, "#49625b", "end")
    for i, row in enumerate(rows):
        y = 168 + 43 * i
        label = {"tSNE": "t-SNE", "IF": loc("Isolation Forest", "孤立森林")}.get(row["method"], row["method"])
        text(32, y+7, label, 21, weight=600)
        a = x(date.fromisoformat(row["broad_date"]))
        censored = not row["title_date"]
        b = x(CUTOFF if censored else date.fromisoformat(row["title_date"]))
        dash = ' stroke-dasharray="7 6"' if censored else ""
        svg.append(f'<path d="M{a} {y} H{b}" stroke="#709b8b" stroke-width="4"{dash}/>')
        if censored:
            svg.append(f'<path d="M{b-9} {y-8} l9 8 -9 8" fill="none" stroke="{INK}" stroke-width="3"/>')
            delta = loc("Open", "未观测到")
        else:
            delta = f'{int(row["gap_days"]):,}'
            end(b, y)
        if a == b:
            svg.append(f'<circle cx="{a}" cy="{y}" r="12.5" fill="none" stroke="{GREEN}" stroke-width="4"/>')
        else:
            start(a, y)
        text(1087, y+7, delta, 21, INK, "end", 600)
    text(32, 522, loc("Dates use the first arXiv version. LOF had no qualifying title by 31 Dec 2025.",
                      "按 arXiv 首版提交日计。虚线表示截至 2025 年 12 月 31 日，LOF 仍无合格题名记录。"),
         20, "#435e54")
    return "\n".join(svg + ["</g>", "</svg>", ""])


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true", help="Compare without writing")
    args = parser.parse_args()
    for zh in (False, True):
        path = HERE / ("astronomy.zh-CN.svg" if zh else "astronomy.svg")
        data = figure(zh).encode("utf-8")
        if args.check:
            if path.read_bytes() != data:
                raise SystemExit(f"Regenerate {path.name} with diffusion/plot.py")
        else:
            path.write_bytes(data)


if __name__ == "__main__":
    main()
