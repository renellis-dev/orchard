# SPDX-License-Identifier: MIT
"""Exercise the semantic checker on damaged copies without using the hash manifest."""

import json
import shutil
import subprocess
import sys
import tempfile
from pathlib import Path

if not __debug__:
    raise SystemExit("Do not use -O")
base = Path(__file__).resolve().parents[1]


def test(target):
    shutil.copyfile(base / "verify.py", target / "verify.py")
    shutil.copytree(base / "evidence", target / "evidence")
    (target / "checks").mkdir()
    for name in ("burning", "census34", "clueproof", "exchange", "sports_limits", "token45"):
        shutil.copyfile(base / "checks" / f"{name}.py", target / "checks" / f"{name}.py")
    cases = []

    def run(cmd):
        res = subprocess.run(
            [sys.executable, "-I", "-S", "-B", "-X", "utf8", "verify.py", cmd],
            cwd=target,
            capture_output=True,
            encoding="utf8",
            timeout=300,
        )
        assert res.returncode != 0 and " PASS " not in res.stdout
        return res

    def check(k, title, fn):
        p = target / "evidence" / (k + ".json")
        raw = p.read_bytes()
        val = json.loads(raw)
        fn(val)
        p.write_text(json.dumps(val), encoding="utf8")
        assert p.read_bytes() != raw
        try:
            res = run(k)
            assert "AssertionError" in res.stderr, res.stderr[-460:]
            cases.append(
                dict(case=k, damage=title, result="rejected", exception="AssertionError")
            )
        finally:
            p.write_bytes(raw)

    check(
        "01",
        "把修复后的第 1 个设置改为重复行",
        lambda a: a["repaired"][0].__setitem__(0, a["repaired"][0][1]),
    )
    check("02", "翻转首轮第一场主客", lambda a: a["candidate"][0][0].reverse())
    check("03", "向归一化势的构造例加一个错误", lambda a: a["example"][0].__setitem__(0, 10**3))
    check("06", "删去一条应取 1 的射线", lambda a: a["removals"][0].pop())
    check("07", "删去边长六的一个阵元", lambda a: a[0]["new"].pop())
    check("08", "将原解的一点改成重复点", lambda a: a["base"].__setitem__(0, a["base"][1]))
    check("09", "把一层颜色改成全零", lambda a: a["three_three"]["3"].__setitem__(0, "0" * 9))
    check("10", "把候选支配集缩为 44 个", lambda a: a["p"].pop())
    assert "Usage:" in run("11").stderr
    print(
        f"Rejected {len(cases)} damaged certificates and an invalid case number in a temporary directory.",
        flush=True,
    )


if __name__ == "__main__":
    with tempfile.TemporaryDirectory(prefix="orchard-negative-") as directory:
        test(Path(directory))
