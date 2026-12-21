# SPDX-License-Identifier: MIT
"""Optional round-trip from the published PDF. Requires PyMuPDF (tested on 1.26.7).

This is separate from the default checks, which need only Python.
The two validators below read temporary JSON derived from the actual printed rows.
"""
import json
import re
import shutil
import subprocess
import sys
import tempfile
from pathlib import Path

import pymupdf

ROOT = Path(__file__).resolve().parent


def require(ok, message):
    if not ok:
        raise ValueError(message)


def read_rows(doc, first, cell, count):
    rows = []
    for page in (first, first + 1):
        text = doc[page - 1].get_text()
        require(f"中心 {cell}" in text, f"page {page} does not identify cell {cell}")
        rows.extend((k, int(v)) for k, v in re.findall(
            r"(?m)^([a-z][a-z0-9*]+)\s+([0-9]{1,28})$", text))
    require(len(rows) == len(dict(rows)) == count, f"cell {cell} is missing or repeats rows")
    source = ROOT / "certificates" / f"{cell}.json"
    require(rows == sorted(json.loads(source.read_bytes()).items()), f"cell {cell} differs")
    return dict(rows)


def main():
    with tempfile.TemporaryDirectory() as temp:
        root = Path(temp)
        (root / "certificates").mkdir()
        with pymupdf.open(ROOT / "paper.zh-CN.pdf") as doc:
            require(len(doc) == 17, "unexpected page count")
            for first, cell, size in ((12, 0, 198), (14, 2, 205), (16, 3, 216)):
                data = read_rows(doc, first, cell, size)
                path = root / "certificates" / f"{cell}.json"
                path.write_text(json.dumps(data, indent=2) + "\n", encoding="ascii", newline="\n")
                print(f"Pages {first} and {first + 1}: {size} printed rows match.", flush=True)
        for name, args in (("verify.py", ["--self-test"]), ("crosscheck.py", [])):
            shutil.copyfile(ROOT / name, root / name)
            subprocess.run([sys.executable, "-I", "-S", "-B", name, *args], cwd=root, check=True)


if __name__ == "__main__":
    main()
