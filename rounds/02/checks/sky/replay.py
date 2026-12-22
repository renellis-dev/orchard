# SPDX-License-Identifier: MIT
"""Recheck the original catalogues. Requires three external input files."""
from pathlib import Path
import argparse
import hashlib
import json
import shutil
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
from inputs import check_tsv

SOURCES = {
    "nasa-main.tdat.gz": "nasa-source",
    "tablea1.tsv": "published",
    "gaia.tsv": "gaia-source",
}


def main():
    if not __debug__:
        raise SystemExit("Use Python without -O.")
    parser = argparse.ArgumentParser(description=__doc__)
    choice = parser.add_mutually_exclusive_group(required=True)
    choice.add_argument("--inputs", type=Path, help="Folder containing the three files")
    choice.add_argument("--sources", action="store_true", help="Print URLs and original SHA-256 digests")
    args = parser.parse_args()
    with tempfile.TemporaryDirectory(prefix="orchard-sky-") as temp:
        d = Path(temp)
        for file in (HERE / "data").glob("*.json"):
            shutil.copyfile(file, d / file.name)
        for name, key in SOURCES.items():
            src = json.loads((d / (key + ".json")).read_bytes())
            if args.sources:
                print(name, src["url"], src["sha"], sep="\n")
                continue
            local = d / name
            shutil.copyfile(args.inputs / name, local)
            if name.endswith(".tsv"):
                check_tsv(local)
            elif hashlib.sha256(local.read_bytes()).hexdigest() != src["sha"]:
                raise ValueError(f"Unexpected Hipparcos file: {name}")
        if args.sources:
            return
        for task in ("hip_verify", "secondary", "family", "gaia_verify", "sensitivity", "deletion"):
            subprocess.run(
                [sys.executable, "-ISB", "-X", "utf8", str(HERE / (task + ".py")), str(d)],
                cwd=d, check=True,
            )


if __name__ == "__main__":
    main()
