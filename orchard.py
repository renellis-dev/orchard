# SPDX-License-Identifier: MIT
"""Run Orchard's offline evidence checks. Python 3.10+, no packages required."""

import argparse
import hashlib
import json
import subprocess
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent
BUNDLES = {
    "diffusion": (
        "Knowledge diffusion across fields, search coverage and dated evidence",
        [("diffusion/verify.py",), ("diffusion/plot.py", "--check")],
    ),
    "round2": (
        "Second round of discovery, replication and robustness checks",
        [("rounds/02/verify.py",)],
    ),
    "round3": (
        "Ten research attempts, from tomography settings to four-token domination",
        [("rounds/03/verify.py",)],
    ),
    "cold-chain": ("A coverage counterexample", [("cases/cold-chain/verify.py",)]),
    "lih": (
        "A matching construction and lower bound",
        [("cases/lih/verify.py", "--self-test")],
    ),
    "wetlands": (
        "Several optimal maps at the same score",
        [("cases/wetlands/verify.py", "--self-test")],
    ),
    "atg": (
        "Arithmetic tensor geometry, rational stars, the book and overlapping tensors",
        [
            ("cases/atg/verify.py", "--self-test"),
            ("cases/atg/compose.py",),
            ("cases/atg/region.py",),
        ],
    ),
    "etg": (
        "Euclidean tensor geometry: 64/3 and 100 optimal matrices for the cubic bridge",
        [
            ("cases/etg/verify.py", "--self-test"),
            ("cases/etg/render_lean.py", "--check"),
            ("cases/etg/audit.py",),
        ],
    ),
    "pilot": (
        "Selection, keyword errors and ten primary comparisons",
        [
            ("pilot/screen.py",),
            ("pilot/checks/apple.py",),
            ("pilot/checks/schedule.py",),
            ("pilot/checks/coverage.py",),
            ("pilot/checks/routes.py", "garut"),
            ("pilot/checks/timetable.py",),
            ("pilot/checks/routes.py", "eggs"),
            ("pilot/checks/cutting.py",),
            ("pilot/checks/stations.py",),
            ("pilot/checks/wind.py",),
            ("pilot/checks/kings.py",),
        ],
    ),
}


def integrity(target):
    """Check tracked evidence bytes before interpreting any results."""
    paths = {
        "pilot": ("pilot/",),
        "diffusion": ("diffusion/",),
        # Round 2 reuses the original inputs and the software event ledger.
        "round2": ("rounds/02/", "cases/lih/", "cases/wetlands/", "diffusion/data/"),
        "round3": ("rounds/03/",),
    }
    prefix = paths.get(target, (f"cases/{target}/",))
    count = 0
    for line in (ROOT / "evidence.sha256").read_text(encoding="ascii").splitlines():
        digest, filename = line.split("  ", 1)
        if filename.startswith(prefix):
            path = ROOT / filename
            if (
                not path.resolve().is_relative_to(ROOT)
                or hashlib.sha256(path.read_bytes()).hexdigest() != digest
            ):
                raise ValueError(f"Changed evidence file: {filename}")
            count += 1
    if not count:
        raise ValueError(f"No checksums found for {target}")


def execute(script, *args, capture=False):
    # Invoke only the fixed programs above and below. Data never selects executable paths.
    result = subprocess.run(
        [sys.executable, "-I", "-S", "-B", str(ROOT / script), *args],
        cwd=ROOT,
        stdout=subprocess.PIPE if capture else None,
        check=True,
    )
    return result.stdout


def verify(target, full):
    heading, checks = BUNDLES[target]
    print(f"\n[{target}] {heading}", flush=True)
    integrity(target)
    for command in checks:
        if full and target in {"round2", "round3"}:
            execute(*command, "--full")
        else:
            execute(*command)
    if target == "round2":
        print("For catalogue inputs, Lean and the optional sweep, see rounds/02/verification.md.")
    if target == "round3":
        print("For the separate CP-SAT and C# checks, see rounds/03/verification.md.")
    if target == "atg":
        if full:
            execute("cases/atg/crosscheck.py")
            execute("cases/atg/2026-12-28/verify.py")
        else:
            execute("cases/atg/2026-12-28/verify.py", "--inventory-only")
        print("Python checks only. For both Lean builds, see cases/atg/README.md.")
    if target == "etg":
        if full:
            execute("cases/etg/crosscheck.py")
            execute("cases/etg/small_orders.py")
            execute("cases/etg/diagram.py")
        print("For real inequalities and kernel replay, see cases/etg/README.md.")
    if full and target == "lih":
        print("Running the second implementation of the lower bound.", flush=True)
        execute("cases/lih/crosscheck.py")
        execute("cases/lih/triangles.py")
    if full and target == "wetlands":
        for weight, name in [("0.1", "flow10"), ("100", "flow20"), ("1", "flow")]:
            saved = ROOT / "cases" / "wetlands" / "certificates" / f"{name}.json"
            rebuilt = execute("cases/wetlands/solve.py", "--blm", weight, capture=True)
            if json.loads(rebuilt) != json.loads(saved.read_bytes()):
                raise ValueError(f"Reconstructed witness differs at BLM {weight}")
        print("All three max-flow witnesses regenerated.", flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    sub = parser.add_subparsers(dest="action", required=True)
    sub.add_parser("list", help="show available checks")
    check = sub.add_parser("verify", help="verify a case or the complete collection")
    check.add_argument("target", choices=["all", *BUNDLES], default="all", nargs="?")
    check.add_argument(
        "--full",
        action="store_true",
        help="include extra Python checks for rounds 2 and 3, LiH, ATG, ETG and wetlands",
    )
    args = parser.parse_args()
    if args.action == "list":
        for key, (heading, _) in BUNDLES.items():
            print(f"{key:<12} {heading}")
        return
    if sys.version_info < (3, 10) or not __debug__:
        parser.error("Use Python 3.10 or later, without -O.")
    targets = BUNDLES if args.target == "all" else [args.target]
    for target in targets:
        verify(target, args.full)
    print("\nAll requested checks passed. This verifies calculations on the supplied inputs.")


if __name__ == "__main__":
    main()
