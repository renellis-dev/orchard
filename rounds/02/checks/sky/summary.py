# SPDX-License-Identifier: MIT
"""Reconcile the derived tables. See replay.py for a recheck from catalogues."""
import csv
import hashlib
import json
from pathlib import Path

here = Path(__file__).resolve().parent
data = here / "data"


def load(key):
    return json.loads((data / (key + ".json")).read_bytes())


def main():
    if not __debug__:
        raise SystemExit("Use Python without -O.")
    prediction = load("prediction")
    assert hashlib.sha256((data / "prediction.json").read_bytes()).hexdigest() == load("locked")["expected_sha"]
    assert len(prediction) == 35 and sum(map(len, prediction)) == 406
    results = load("sky-results")["groups"]
    out = load("gaia-results")["profiles"]["main"]["out"]
    for key in ("P", "S", "S406"):
        group = out[key]
        members = group["individual"]
        assert len(members) == group["count"]
        for k, column in (("n", "stars"), ("hits", "matched"), ("three", "three"),
                          ("same", "same"), ("different", "different")):
            assert sum(x[k] for x in members) == group[column]
        if key in ("P", "S"):
            item = results["metrics"]["binary64"][key + "80"]
            assert (item["groups"], item["n"]) == (group["count"], group["stars"])
    assert results["budget"]["count"] == out["S406"]["stars"] == out["P"]["stars"] == 406
    assert [out[key]["matched"] for key in ("P", "S406", "S")] == [94, 99, 131]
    assert out["gain"]["stars"] == out["loss"]["stars"] == 46
    assert out["gain"]["matched"] - out["loss"]["matched"] == 99 - 94
    with (here.parents[1] / "tables/sky-groups.csv").open(encoding="utf-8-sig", newline="") as f:
        rows = list(csv.reader(f))[1:]
    assert len(rows) == 47
    ids = set()
    for row, g in zip(rows, out["S"]["individual"]):
        assert [int(row[i]) for i in (0, 1, 6, 7, 8, 9)] == [g[k] for k in ("g", "n", "hits", "three", "same", "different")]
        numbers = set(row[-1].split())
        assert len(numbers) == g["n"] and not ids & numbers
        ids.update(numbers)
    assert len(ids) == 540
    print("Derived groups and matched counts agree. Use replay.py for raw inputs.")


if __name__ == "__main__":
    main()
