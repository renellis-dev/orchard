# SPDX-License-Identifier: MIT
"""Offline checks of observed records. No search, software installation or data download."""
import csv
from datetime import date
import itertools
import json
from pathlib import Path
import statistics
import sys

BASE = Path(__file__).resolve().parent
DATA = BASE / "data"
sys.path.insert(0, str(BASE))
import astronomy


def rows(filename):
    with (DATA / filename).open(encoding="utf-8-sig", newline="") as handle:
        return list(csv.reader(handle))[1:]


def study_software():
    en, zh = rows("events.csv"), rows("events.zh-CN.csv")
    assert len(en) == len(zh) == 30
    for x, y in zip(en, zh, strict=True):
        assert (x[0], x[2], x[5:]) == (y[0], y[2], y[5:])
        assert x[5].startswith("https://")
    when = {x[0]: x[2] for x in en}
    assert len(when) == len(en)

    def get(name):
        return json.loads((DATA / "software" / (name + ".json")).read_bytes())

    # A release entry, a commit date and a source path represent different evidence.
    releases = get("acqua-index")["data"]
    release, = get("acqua-tag")["data"]
    code = get("acqua-code")
    initial, tagged = code["tracked"]
    assert min(releases, key=lambda x: x["published_at"]) == release
    assert release["published_at"][:10] == when["acqua"] and not release["draft"]
    assert tagged["date"] == release["created_at"]
    assert initial["date"][:10] == when["acquacommit"]
    assert tagged["files"][0]["blob"] == code["matched_label"]["blob"]
    assert release["tag_name"] == code["matched_label"]["tag"] == "0.1.0"
    proof = {"acqua": release}

    packages = get("release-clock")["records"]
    early = get("release-terra")["records"]
    assert (len(packages), len(early)) == (65, 106)
    assert all("error" not in z for z in packages + early)
    for name, package, version, flag in (
        ("qiskit", "qiskit-aqua", "0.2.0", "lf"),
        ("pyquil", "pyquil", "2.2.0", "clique"),
    ):
        row = next(q for q in packages if q["name"] == package
                   and any(flag in f["features"] for f in q["hits"]))
        assert row["date"][:10] == when[name] and row["version"] == version
        proof[name] = {k: row[k] for k in ("file", "date", "url", "sha")}
        proof[name]["sections"] = {
            f["path"]: f["sha"] for f in row["hits"] if flag in f["features"]
        }
    for name, version, suffix, line in (
        ("qisgroup", "0.3.3", "qi/pauli.py", 178),
        ("qisgreedy", "0.3.8", "apps/optimization.py", 202),
    ):
        row = next(q for q in early if q["name"] == "qiskit" and q["version"] == version)
        assert row["date"][:10] == when[name]
        assert any(x["path"].endswith(suffix) and line in x["features"].get("tpb", [])
                   for x in row["hits"])
        proof[name] = {k: row[k] for k in ("file", "date", "url", "sha")}

    saved = get("durations")
    assert proof == saved["package_evidence"]
    for col, days in saved["observed_gaps_days"].items():
        a, b = col.split("__")
        assert days == (date.fromisoformat(when[b]) - date.fromisoformat(when[a])).days
    for col, years in saved["difference_in_year_labels"].items():
        a, b = col.split("__")
        assert years == int(when[b][:4]) - int(when[a][:4])
    day = saved["observed_gaps_days"]
    assert [day["tpb__" + end] for end in ("acqua", "qiskit", "mcc")] == [424, 466, 811]
    assert day["acqua__mcc"] == 387
    print("Software  | 30 events and controls, 171 archives. GitHub +424 d, PyPI +466 d, comparison +811 d.")


def study_astronomy():
    result = astronomy.check()
    en, zh = rows("astronomy.csv"), rows("astronomy.zh-CN.csv")
    assert len(en) == len(zh) == len(result["events"]) == 8
    observed = []
    for row, native in zip(en, zh, strict=True):
        name = row[0]
        item = result["events"][name]
        assert name == native[0]
        assert row[1:3] == [native[1], native[3]] == [str(item["anchor"]), item["link"]]
        for arm, k, j in (("A", 3, 4), ("T", 7, 13)):
            assert row[k] == native[j] == str(item["size"][arm])
            event = item[arm] or {}
            assert row[k+1] == native[j+1] == event.get("date", "")
            assert row[k+2] == native[j+8] == event.get("proof", "")
            if event:
                assert str(event["year_lag"]) == native[j+3]
                assert str(event["day_lag"] if event["day_lag"] is not None else "") == native[j+4]
        assert row[-2:] == native[-2:]
        if item["T"] is None:
            assert name == "LOF" and row[-2:] == ["", "2025"] and item["censor"] == 2025
            continue
        assert int(row[-2]) == item["diff"] and not row[-1]
        observed.append((row[4], row[8], item["diff"]))
    flips = sum((a[0] < b[0]) != (a[1] < b[1])
                for a, b in itertools.combinations(observed, 2))
    assert len(observed) == 7 and flips == len(result["flips"]) == 5
    assert statistics.median(t[2] for t in observed) == 1133
    print("Astronomy | 8 methods, 7 pairs, median gap 1,133 d, 5/21 reversals. LOF follow-up 4,126 d earlier.")


def study_forestry():
    timeline = rows("forestry.csv")
    assert all(len(x) == 6 and x[3].startswith("https://") for x in timeline)
    year = {x[0]: int(x[1]) for x in timeline}
    assert [year[c] - year["cohen"] for c in
            ("listing", "report", "revision", "journal", "erratum")] == [19, 21, 22, 23, 27]
    print("Forestry  | Calendar-year gaps: dated listing 19, worked report 21, journal 23.")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O.")
    study_astronomy()
    study_software()
    study_forestry()
