# SPDX-License-Identifier: MIT
"""Optional, numerical. Verify diagnostic.csv with NumPy, no SciPy.
Requires Python >=3.10 with numpy available. The proof in verify.py
is independent of this diagnostic and has no third-party dependency.
"""

import csv
import hashlib
import itertools
import json
import math
from pathlib import Path

import numpy as np

HERE = Path(__file__).resolve().parent


def read(name):
    return json.loads((HERE / name).read_text("utf8"))


def build():
    assert (
        hashlib.sha256((HERE / "lih_jw.json").read_bytes()).hexdigest()
        == "86da70308552850a56045fdae64003b3760980d8b365056306802e18f9999d6f"
    )
    table = read("lih_jw.json")
    words = list(table)
    weights = np.array([v[0] for v in table.values()])
    spin = [sum(1 << (2 * q) for q in subset) for subset in itertools.combinations(range(6), 2)]
    basis = np.array(sorted(a + 2 * b for a in spin for b in spin))
    assert len(basis) == 225 and basis[0] == 15
    perm = []
    amp = []
    # A Y acts on |b> as i*(-1)^b |1-b>. Every word here has even Y count.
    # Store each Pauli's action on the 225 sector input vectors; never truncate
    # its 4096-dimensional output before taking a variance.
    H = np.zeros((4096, basis.size))
    cols = np.arange(basis.size)
    for coeff, w in zip(weights, words):
        mask = sum(1 << i for i, z in enumerate(w) if z in "XY")
        phase = sum(1 << i for i, z in enumerate(w) if z in "YZ")
        y = w.count("Y")
        assert y % 2 == 0
        index = basis ^ mask
        value = np.array(
            [coeff * (-1) ** ((int(b) & phase).bit_count() + y // 2) for b in basis]
        )
        perm.append(index)
        amp.append(value)
        H[index, cols] += value
    assert np.max(np.abs(H[basis] - H[basis].T)) < 1e-9
    energy, vec = np.linalg.eigh(H[basis])
    residual = H @ vec[:, 0]
    residual[basis] -= vec[:, 0] * energy[0]
    assert np.linalg.norm(residual) < 1.0e-8
    print("Electronic E (identity omitted)", energy[0], "residual", np.linalg.norm(residual))
    inputs = np.stack(
        [np.eye(len(basis))[0], vec[:, 0], np.ones(len(basis)) / math.sqrt(len(basis))]
    )
    vectors = {}
    for lab, state in zip(("HF", "ground", "equal"), inputs):
        proj = np.zeros((len(words), 4096))
        proj[np.arange(len(words))[:, None], np.array(perm)] = np.asarray(amp) * state[None, :]
        mean = proj[:, basis] @ state
        proj[:, basis] -= mean[:, None] * state[None, :]
        vectors[lab] = proj
    # Variance of a traceless Pauli sum on the maximally mixed state.
    vectors["mixed"] = np.diag(weights)
    return vectors, words


def main():
    if not __debug__:
        raise SystemExit("Do not use -O")
    vectors, words = build()
    partitions = read("partitions.json")
    assert len(partitions) == 9
    with (HERE / "diagnostic.csv").open(encoding="utf8", newline="") as f:
        rows = list(csv.DictReader(f))
    assert len(rows) == 36
    results = {}
    for key, c in partitions.items():
        k = max(c) + 1
        assert set(c) == set(range(k)) and len(c) == len(words)
        groups = [[i for i, u in enumerate(c) if u == j] for j in range(k)]
        for g in groups:
            for i, j in itertools.combinations(g, 2):
                assert (
                    not sum(
                        a != "I" and b != "I" and a != b for a, b in zip(words[i], words[j])
                    )
                    % 2
                )
        src = {
            "Z18_as_is": "published18.txt",
            "O17_as_is": "group17.txt",
            "O17_HF": "reference17.txt",
        }.get(key)
        if src:
            published = [
                set(row.split()) for row in (HERE / src).read_text("ascii").splitlines()
            ]
            assert published == [set(words[i] for i in g) for g in groups]
        for lab, matrix in vectors.items():
            sd = np.array([np.linalg.norm(np.sum(matrix[ix], axis=0)) for ix in groups])
            results[key, lab] = (k, float(np.sum(sd) ** 2), float(k * (sd @ sd)))
    maxerr = 0.0
    for line in rows:
        key = line["partition"] + "_" + line["covariance_used_in_search"]
        k, a, b = results.pop((key, line["evaluation_state"]))
        assert k == int(line["n_groups"])
        maxerr = max(
            maxerr,
            abs(a - float(line["ideal_eps2_M"])),
            abs(b - float(line["equal_per_group_eps2_M"])),
        )
    assert not results and maxerr < 1.0e-8
    print("Verified all 9 x 4 diagnostics. Largest absolute discrepancy", maxerr)


if __name__ == "__main__":
    main()
