# SPDX-License-Identifier: MIT
"""Build the offline notebook from the round 3 notes, scripts and data."""

import argparse
import json
import posixpath
import re
import sys
from base64 import b64encode
from html import escape
from pathlib import Path

if not __debug__:
    raise SystemExit("Do not use -O")
D = Path(__file__).resolve().parent
O = D.parent
sys.path.insert(0, str(D))
from examples import produce  # noqa: E402

INDEX = [
    (
        "量子测量设置",
        "覆盖阵与路径",
        "表中少了 17 项覆盖，替换哪两行能补齐？",
        "523 → 540",
        "表格核查",
    ),
    (
        "棒球赛程",
        "组合优化",
        "固定每轮主客队，八支队伍的路程能有多接近？",
        "0.0992 km",
        "精确优化",
    ),
    (
        "六阶幻图",
        "组合辨认",
        "在 154,656 张合法图中认出一张，要问几格？",
        "8 格 / 5 格",
        "衍生问题",
    ),
    (
        "超立方体点火",
        "极值组合",
        "想再省一轮，每轮至少要揭开多少个顶点？",
        "n²/2 + O(n)",
        "一般界",
    ),
    ("六边形三分", "离散几何", "三块的面积差达到最坏上界，有多常见？", "1.6346%", "渐近密度"),
    (
        "120 胞体",
        "量子基础",
        "每条射线恰用两次，临界证明最多能有多少组基？",
        "147 组",
        "受限极值",
    ),
    ("稀疏成像阵列", "加法组合", "怎样用最少八对最近邻填满整个和阵列？", "8 对", "唯一构造"),
    (
        "立方格换点",
        "离散几何",
        "从已知 74 点出发，至少要换掉多少点才有机会？",
        "至少 13 点",
        "局部排除",
    ),
    ("环面星染色", "图着色", "含奇边的反例最小有多大？", "72 个点", "精确分类"),
    (
        "四棋子图",
        "图论与覆盖",
        "330 种落子状态，最少选多少种可以一步覆盖？",
        "45 个状态",
        "精确值",
    ),
]
names = {f"{k:02d}": v[0] for k, v in enumerate(INDEX, 1)}
names.update(
    {"04-linear": "点火附录", "README": "总览", "search": "选题与查新", "replay": "如何复核"}
)
# Only the public replay files are embedded. No downloads during build or replay.
pages_by_name = {k: "notes/" + k + ".zh-CN.md" for k in names}
pages_by_name.update(
    README="README.zh-CN.md", search="search.zh-CN.md", replay="verification.zh-CN.md"
)
route = {v: k for k, v in pages_by_name.items()}
upstream = "https://github.com/renellis-dev/orchard/blob/main/"
# Fix the download inventory so a local draft or extra data file cannot
# accidentally enter an HTML rebuild.
ATTACHMENTS = (
    "checks/Count.cs",
    "checks/Recensus.cs",
    "checks/Trade.cs",
    "checks/Turan8.cs",
    "checks/burning.py",
    "checks/census34.py",
    "checks/check_full.py",
    "checks/clueproof.py",
    "checks/exchange.py",
    "checks/full.ps1",
    "checks/negative.py",
    "checks/sports_A.py",
    "checks/sports_B.py",
    "checks/sports_limits.py",
    "checks/token45.py",
    "evidence/01.json",
    "evidence/02-control.json",
    "evidence/02-exactA.log",
    "evidence/02-exactB.log",
    "evidence/02-recheckB.log",
    "evidence/02-rounds.csv",
    "evidence/02-tail.json",
    "evidence/02-totals.csv",
    "evidence/02.json",
    "evidence/03-boards.jsonl",
    "evidence/03-check.json",
    "evidence/03-clues.json",
    "evidence/03.json",
    "evidence/06.json",
    "evidence/07.json",
    "evidence/08.json",
    "evidence/09.json",
    "evidence/10.json",
    "evidence/attempts.csv",
    "evidence/extended.log",
    "evidence/queries.json",
    "evidence/sources.json",
    "evidence/standard.log",
    "evidence/trade.json",
    "verify.py",
    "viewer/build.py",
    "viewer/examples.py",
    "viewer/lab.css",
    "viewer/lab.js",
)
available = {name: O / name for name in ATTACHMENTS}
files = {}


def attachment(key):
    p = available[key]
    assert p.resolve().is_relative_to(O) and not p.is_symlink() and p.is_file()
    files[key] = b64encode(p.read_bytes()).decode("ascii")
    return p


def inline(s):
    def substitute(m):
        w = m[0]
        if w.startswith(chr(96)):
            return "<code>" + escape(w[1:-1]) + "</code>"
        if w.startswith("**"):
            return "<strong>" + inline(w[2:-2]) + "</strong>"
        label, href = w[1:-1].split("](", 1)
        if href.startswith("https://"):
            return f'<a rel="noopener noreferrer" target="_blank" href="{escape(href)}">{escape(label)}</a>'
        if href in route:
            return f'<a href="#{route[href]}">{escape(label)}</a>'
        if href == "notebook.zh-CN.html":
            return '<a href="#README">总览</a>'
        if href in (
            "verification.md",
            "README.md",
            "../../CONTRIBUTING.md",
            "../../NOTICE.md",
            "../../evidence.sha256",
            "../../README.zh-CN.md",
            "../02/README.zh-CN.md",
        ):
            link = upstream + posixpath.normpath(posixpath.join("rounds/03", href))
            return f'<a rel="noopener noreferrer" target="_blank" href="{escape(link)}">{escape(label)}</a>'
        p = attachment(href)
        return f'<a class="dl" data-source="{escape(href)}" href="{escape(href)}" download="{escape(p.name)}">{escape(label)}<span aria-hidden="true"> ↓</span></a>'

    out = ""
    i = 0
    for m in re.finditer(r"\[[^\]\n]+\]\([^\)\n]+\)|\*\*[^*]+\*\*|`[^`]+`", s):
        out += escape(s[i : m.start()]) + substitute(m)
        i = m.end()
    return out + escape(s[i:])


def body(s):
    lines = s.splitlines()
    a = []
    i = 0
    while i < len(lines):
        l = lines[i].strip()
        i += 1
        if not l:
            continue
        if l == "---":
            a.append("<hr>")
            continue
        if l.startswith("#"):
            h = len(l) - len(l.lstrip("#"))
            a.append(f"<h{h}>" + inline(l[h:].strip()) + f"</h{h}>")
            continue
        if l.startswith(chr(96) * 3):
            t = []
            while not lines[i].startswith(chr(96) * 3):
                t.append(lines[i])
                i += 1
            i += 1
            a.append('<pre tabindex="0">' + escape("\n".join(t)) + "</pre>")
            continue
        if l.startswith("|") and l.endswith("|"):
            ts = [l]
            while i < len(lines) and lines[i].startswith("|") and lines[i].endswith("|"):
                ts.append(lines[i])
                i += 1
            rows = [[v.strip() for v in r[1:-1].split("|")] for r in ts]
            assert len(rows) > 2 and all(len(u) == len(rows[0]) for u in rows), rows[:1]
            a.append(
                '<div class="tablewrap" tabindex="0"><table><thead><tr>'
                + "".join("<th>" + inline(z) + "</th>" for z in rows[0])
                + "</tr></thead><tbody>"
            )
            for row in rows[2:]:
                a.append(
                    "<tr>"
                    + "".join(
                        ('<td class="num">' if rows[1][j].endswith(":") else "<td>")
                        + inline(v)
                        + "</td>"
                        for j, v in enumerate(row)
                    )
                    + "</tr>"
                )
            a.append("</tbody></table></div>")
            continue
        if re.match(r"(?:- |\d+\. )", l):
            kind = "ul" if l.startswith("-") else "ol"
            pat = r"^- " if kind == "ul" else r"^\d+\. "
            a.append("<" + kind + ">")
            i -= 1
            while i < len(lines) and re.match(pat, lines[i]):
                a.append("<li>" + inline(re.sub(pat, "", lines[i])) + "</li>")
                i += 1
            a.append("</" + kind + ">")
            continue
        a.append("<p>" + inline(l) + "</p>")
    return "\n".join(a)


def source(k):
    f = pages_by_name[k]

    def resolve(m):
        ref = m[1]
        if ref.startswith("https://"):
            return m[0]
        return "](" + posixpath.normpath(posixpath.join(posixpath.dirname(f), ref)) + ")"

    return re.sub(r"\]\(([^)]+)\)", resolve, (O / f).read_text(encoding="utf-8"))


def article(k):
    lines = source(k).splitlines()
    title = re.sub(r"^\d\d　", "", lines[0][2:])
    label = (
        "札记 " + k + "　/　" + INDEX[int(k) - 1][1]
        if k.isdigit()
        else "研究说明　/　" + names[k]
    )
    hdr = f'<div class="cap">{label}</div><h1>{escape(title)}</h1>'
    if k.isdigit():
        first = next(i for i in range(3, len(lines)) if lines[i].strip())
        rest = body("\n".join(lines[first + 1 :]))
        part = '<p class="lead">' + inline(lines[first]) + "</p>"
        part += f'<section class="bench" id="lab{k}"></section>'
        nf = str(int(k) + 1).zfill(2) if int(k) < 10 else "replay"
        nxt = f'<a class="next" href="#{nf}">接着读　{names[nf]} →</a>'
    else:
        part = ""
        rest = body("\n".join(lines[2:]))
        nxt = '<a class="next" href="#README">返回总览 ↑</a>'
    return (
        f'<article id="p{k}" hidden>{hdr}{part}<div class="notes">{rest}</div>{nxt}</article>'
    )


def overview():
    rows = []
    for k, (name, topic, ask, num, tag) in enumerate(INDEX, 1):
        rows.append(
            f'<a class="entry" href="#{k:02d}"><span class="id">{k:02d}</span><span class="what"><b>{name}</b><small>{ask}</small></span><span class="how"><em>{num}</em><small>{tag}</small></span><span class="arrow" aria-hidden="true">↗</span></a>'
        )
    return (
        """<article id="pREADME"><div class="cap">跨学科发现主线　 /　 2026.12.28</div>
 <header class="head"><div><h1>十篇论文，十次求解</h1>
 <p>用其他领域已有的方法，重新检查一张表、一个界，或一个尚未解决的例子。每题都附原文链接、推理和能重做的证据。</p></div>
 <svg class="branch" viewBox="0 0 200 152" aria-hidden="true"><g fill="none" stroke="currentColor" stroke-width="1.8">
 <path d="M10 137Q52 84 94 79Q141 68 182 23M87 80Q67 54 71 20M105 75Q140 76 164 125M142 55Q152 63 180 63M45 102Q58 105 70 126M68 41L31 55M114 71Q124 46 119 26"/></g>
 <g fill="currentColor"><path d="M71 41Q36 18 58 7Q80 14 71 41M89 77Q86 42 105 41Q112 62 89 77M37 111Q2 91 20 77Q39 81 37 111M123 78Q113 112 91 110Q87 92 123 78M153 100Q185 85 190 101Q184 118 153 100M145 55Q132 21 154 13Q168 28 145 55M157 63Q187 43 198 55Q190 78 157 63M58 46Q20 28 13 42Q23 59 58 46"/></g>
 <g fill="#c66d3e" stroke="#fffcf4" stroke-width="2"><circle cx="34" cy="59" r="10"/><circle cx="71" cy="25" r="8"/><circle cx="119" cy="25" r="11"/><circle cx="181" cy="22" r="9"/><circle cx="160" cy="125" r="12"/><circle cx="73" cy="128" r="13"/><circle cx="172" cy="71" r="9"/><circle cx="139" cy="106" r="9"/><circle cx="54" cy="78" r="11"/><circle cx="50" cy="122" r="9"/></g></svg></header>
 <div class="priority"><span>从这里读起</span><a href="#10">45 个状态覆盖全图</a><a href="#04">点火的临界量</a><a href="#02">八队行程再分配</a></div>
 <div class="catalog-title"><h2>研究目录</h2><small>10 篇札记　·　10 个交互例子</small></div><div class="catalog">"""
        + "".join(rows)
        + """</div>
 <section class="notes"><h2>阅读边界</h2><p>十次尝试按十篇不同主文献计。已知结果、衍生问题、原目标的改进和局部失败分别标明。第 08 题仍没找到第 75 个点。材料与复核程序均由同一助手整理，未经过独立外审。</p>
 <p>这批题主动选择了能验证的对象，不能据此估计成果率或认定优先权。<a href="#search">查看选题与查新</a>　·　<a href="#replay">查看复核步骤</a>　·　<a data-source="evidence/attempts.csv" download="attempts.csv" href="evidence/attempts.csv">逐篇账本 ↓</a></p>
 <details><summary>展开文字版总览与完整账本</summary>"""
        + body(source("README").split("## 先看哪几题")[1])
        + """</details></section></article>"""
    )


def compose():
    pages = overview() + "".join(article(k) for k in names if k != "README")
    seq = ["README"] + [f"{x:02d}" for x in range(1, 11)] + ["search", "replay"]
    nav = "".join(
        f'<a href="#{k}" data-page="{k}"><span>{k if k.isdigit() else ("·" if k != "README" else "⌂")}</span>{names[k]}</a>'
        for k in seq
    )
    opts = "".join(
        f'<option value="{k}">' + (k + " " if k.isdigit() else "") + names[k] + "</option>"
        for k in seq + ["04-linear"]
    )

    def text(name):
        return (D / name).read_text(encoding="utf8")

    d = produce()
    for a in sorted(available):
        attachment(a)
    assert all(key in available for key in re.findall('data-source="([^"]+)"', pages))
    assert all("</script" not in t for t in [d, text("lab.js")])
    blob = json.dumps(files, sort_keys=True, ensure_ascii=False, separators=(",", ":"))
    doc = f"""<!doctype html><html lang="zh-CN"><head><meta charset="utf-8">
 <meta name="viewport" content="width=device-width,initial-scale=1"><meta name="color-scheme" content="light">
 <meta http-equiv="Content-Security-Policy" content="default-src 'none'; script-src 'unsafe-inline'; style-src 'unsafe-inline'; img-src data:; base-uri 'none'; object-src 'none'">
 <meta name="referrer" content="no-referrer"><title>果园 · 十篇论文，十次求解</title><style>{text("lab.css")}</style></head>
 <body><div class="layout"><aside><div class="box"><a class="brand" href="#README" aria-label="果园总览">
 <svg width="34" height="40" viewBox="0 0 38 44" aria-hidden="true"><path fill="#f4be8b" d="M17 15Q10 -3 32 2Q32 16 17 15"/><circle cx="17" cy="28" r="13" fill="#f4be8b"/><path d="M18 29Q18 17 7 7" fill="none" stroke="#174436" stroke-width="2.8"/></svg>
 <span>果园<small>研究札记　第三轮</small></span></a>
 <nav aria-label="目录">{nav}</nav>
 <select id="jump" aria-label="选择章节">{opts}</select>
 <div class="imprint">2026 / 12 / 28<br>研究札记　·　未经外审</div></div></aside>
 <main id="main" tabindex="-1">{pages}<footer><span>果园　·　跨学科发现</span><button id="print">打印本章</button></footer></main></div>
 <script>const notebook={d.strip()}, localFiles={blob};</script><script>{text("lab.js")}</script></body></html>"""
    return (doc + "\n").encode("utf-8")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "--check", action="store_true", help="compare the committed file without overwriting it"
    )
    args = parser.parse_args()
    path = O / "notebook.zh-CN.html"
    content = compose()
    if args.check:
        if path.read_bytes() != content:
            raise SystemExit(
                "Rebuild rounds/03/notebook.zh-CN.html with rounds/03/viewer/build.py"
            )
    else:
        path.write_bytes(content)
    print(
        f"{'Matched' if args.check else 'Built'} {path.name}, {len(files)} attachments, 154656 oriented boards."
    )


if __name__ == "__main__":
    main()
