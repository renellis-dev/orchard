# SPDX-License-Identifier: MIT
"""Check that the mathematical inputs and saved Lean transcripts match the release.

This checks files, not Lean. Use lake build and the separate ReplayProject.lean
entry point for a fresh proof check.
"""
import hashlib
import re
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent
sys.path.insert(0, str(ROOT))
from verify import EDGES, LABELS, PAIRS, SYMMETRIES, check


def sha(p):
    return hashlib.sha256(p.read_bytes()).hexdigest()


def main():
    lean = ROOT / "lean"
    geo = (lean / "Geometry.lean").read_text(encoding="utf8")
    trans = (lean / "Transport.lean").read_text(encoding="utf8")
    pairs = sorted(PAIRS, key=lambda p: (p[1], p[0]))
    for name, items in [("pairs", pairs), ("edges", EDGES)]:
        line = ",".join(f"({i},{j})" for i, j in items)
        check(f"def {name} : List Pair := [{line}]" in geo, name)
    for j, word in enumerate(LABELS):
        digits = ",".join(str("ABC".index(c)) for c in word)
        check(f"| {j} => [{digits}]" in geo, f"word {j}")
    for j, p in enumerate(SYMMETRIES):
        check(f"| {j} => [{','.join(p)}]" in trans, f"symmetry {j}")
    logs = ROOT / "checks"
    build = (logs / "lean-check.txt").read_text(encoding="utf8")
    replay = (logs / "kernel-replay.txt").read_text(encoding="utf8")
    sources = [*lean.glob("*.lean"), lean / "lakefile.toml", lean / "lean-toolchain"]
    saved = {name: code for code, name in re.findall(r"(?m)^([0-9a-f]{64})  (.+)$", build)}
    check({p.name: sha(p) for p in sources} == saved and len(saved) == 18, "changed source")
    audit = (lean / "OrchardETG.lean").read_text(encoding="utf8")
    expected = re.findall(r"(?m)^#print axioms (Orchard\.\w+)$", audit)
    entries = re.findall(r"'(Orchard\.\w+)' depends on axioms: \[(.*?)\]", build)
    check([a for a, _ in entries] == expected and len(expected) == len(set(expected)) == 19,
          "theorems in build transcript")
    for _, axioms in entries:
        check(set(axioms.split(", ")) <= {"propext", "Classical.choice", "Quot.sound"},
              "unexpected axioms")
    check("Build completed successfully." in build and "PASS. Kernel replay" in replay,
          "missing success record")
    check(re.findall(r"(?m)^Rechecked (Orchard\.\w+)$", replay) == expected, "replay")
    print("Matched 15 edges, 28 pair slots, 10 centers, 4 symmetries and 18 Lean project files.")
    print("Found 19 matching theorem entries in the two saved transcripts. No Lean run here.")


if __name__ == "__main__":
    main()
