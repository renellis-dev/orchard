# SPDX-License-Identifier: MIT
"""Replay the pilot's keyword baseline, or score a new title and abstract locally.

The archived features expose what triggered a match without distributing abstracts.
Each family uses two regexes. A four-bit mask records core/title, core/abstract,
secondary/title and secondary/abstract. Rank ties follow rule order.
"""

import argparse
import csv
import hashlib
import json
import re
import unicodedata
from collections import Counter
from pathlib import Path

HERE = Path(__file__).resolve().parent


def rows(name):
    with (HERE / name).open(encoding="utf-8", newline="") as f:
        return list(csv.DictReader(f))


def read(name):
    return json.loads((HERE / name).read_text(encoding="utf-8"))


RULES = read("rules.json")
PATTERNS = {name: tuple(map(re.compile, rules)) for name, rules in RULES["families"].items()}


def features(title, abstract=""):
    def normalize(raw):
        return " ".join(unicodedata.normalize("NFKC", raw).casefold().split())

    title, abstract = normalize(title), normalize(abstract)
    bits = {}
    for label, (core, aux) in PATTERNS.items():
        hits = [
            core.search(title),
            core.search(abstract),
            aux.search(title),
            aux.search(abstract),
        ]
        bits[label] = sum(1 << i for i, hit in enumerate(hits) if hit)
    signals = [
        name
        for name, pattern in RULES["signals"].items()
        if re.search(pattern, title + " " + abstract)
    ]
    return bits, signals


def rank(bits):
    scores = {}
    for label in PATTERNS:
        mask = bits[label]
        if not 0 <= mask <= 15:
            raise ValueError("Invalid feature mask")
        value = sum(w for i, w in enumerate((7, 4, 3, 1)) if mask & (1 << i))
        if value >= 3:
            scores[label] = value
    return sorted(scores, key=lambda k: -scores[k])


def replay():
    if not __debug__:
        raise RuntimeError("Remove -O to enable checks.")
    for name, expected in [
        ("cohort.json", "093198965265fa9e251633cd8061245ad1c03ec38e80fd315eb556cf956b73e0"),
        ("primary.json", "64728955a2aee7c4dc84ef7cd31cade09cf69f004f1d52b09354cb567b21952c"),
    ]:
        assert hashlib.sha256((HERE / name).read_bytes()).hexdigest() == expected
    cohort = read("cohort.json")
    assert cohort["primary"] == read("primary.json")
    primary = [r["id"] for r in cohort["primary"]]
    index = rows("index.csv")
    assert len(index) == len({p["doi"] for p in index}) == 100
    assert [p["doi"] for p in index if p["stage"] == "primary"] == primary
    assert Counter(r["source"] for r in index) == {"search": 68, "targeted": 32}
    for p, r in zip(index, cohort["papers"], strict=True):
        assert (p["ref"], p["doi"], p["title"], p["publication"]) == (
            r["ref"],
            r["id"],
            r["title"],
            r["date"],
        )
    labels = {r["doi"]: r for r in index}
    assert Counter(r["family"] for r in index) == {
        m["family"]: int(m["本批篇数"]) for m in rows("methods.zh-CN.csv")
    }
    search = rows("search.csv")
    assert len(search) == len({p["doi"] for p in search}) == 942
    assert len(read("queries.json")) == 25
    slots = [entry for r in search for entry in r["ranks"].split(" | ")]
    assert len(slots) == 1000 and set(slots) == {
        f"{q}#{k:02}" for q in read("queries.json") for k in range(1, 41)
    }
    by_key = {f["key"]: f for f in rows("features.csv")}
    assert len(by_key) == len(search)
    states = Counter()
    top1 = top3 = 0
    new = []
    for r in search:
        row = by_key[r["key"]]
        proposal = rank({k: int(row[k]) for k in PATTERNS})
        sig = set(row["signals"].split())
        assert sig.issubset(RULES["signals"])
        known = labels.get(r["doi"])
        assert r["ref"] == (known["ref"] if known else "")
        if r["in_window"] == "0":
            status = "date excluded"
        elif known:
            status = "already selected"
            top1 += known["family"] in proposal[:1]
            top3 += known["family"] in proposal[:3]
        elif "review" in sig:
            status = "check type"
        elif r["has_abstract"] == "0":
            status = "need abstract"
        elif not proposal:
            status = "unclassified"
        else:
            status = "read table"
            priority = (
                -len(sig & {"baseline", "limited"}),
                -int("material" in sig),
                int("strong" in sig),
                r["key"],
            )
            new.append((priority, proposal[0]))
        states[status] += 1
    assert states == {
        "date excluded": 105,
        "already selected": 74,
        "check type": 7,
        "need abstract": 283,
        "unclassified": 121,
        "read table": 352,
    }
    assert (top1, top3) == (62, 65)
    print("Pilot: 1,000 ranks / 942 DOIs / 100 selected / 10 primary. Local snapshots match.")
    print(
        "Keyword replay (in-sample): 62/74 first choice, 65/74 in first three. The rules saw the sample."
    )
    print(
        "First ten suggestions:",
        " ".join((s[-1] + "/" + model) for s, model in sorted(new)[:10]),
    )
    # This is a known false positive. A future translator must reject it.
    bits, _ = features("K-nearest neighbor classification of iris flowers")
    assert rank(bits)[0] == "tour"
    print(
        "Known failure reproduced: the word 'neighbor' in a K-nearest neighbor classifier triggers a tour suggestion."
    )


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--title", help="Score one new title instead of replaying the pilot")
    p.add_argument("--abstract", default="")
    args = p.parse_args()
    if args.title:
        bits, signals = features(args.title, args.abstract)
        print(
            json.dumps({"candidates": rank(bits), "signals": signals, "masks": bits}, indent=2)
        )
    elif args.abstract:
        p.error("--abstract requires --title")
    else:
        replay()
