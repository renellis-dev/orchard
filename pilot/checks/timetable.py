# SPDX-License-Identifier: MIT
"""P005. An optimal coloring can coexist with an infeasible timetable."""

import json
from itertools import combinations
from pathlib import Path


def main():
    if not __debug__:
        raise RuntimeError("Remove -O")
    d = json.loads(
        (Path(__file__).resolve().parents[1] / "data/timetable.json").read_text(encoding="utf8")
    )
    course = {int(k): v for k, v in d["teacher_id_semester_credits"].items()}

    def conflict(i, j):
        return course[i][0] == course[j][0] or course[i][1] == course[j][1]

    assert sorted(course) == list(range(1, 22))
    assert len(d["clique"]) == len(d["colors"]) == 8
    assert (
        all(conflict(a, b) for a, b in combinations(d["clique"], 2))
        and len(set(d["clique"])) == 8
    )
    assert sorted(x for g in d["colors"] for x in g) == sorted(course)
    assert all(
        len(g) <= 3 and not any(conflict(a, b) for a, b in combinations(g, 2))
        for g in d["colors"]
    )

    def errors(table):
        out = []
        slots = {int(k): v for k, v in table.items()}
        assert set(slots) == set(course)
        for i, (day, room, start, end) in sorted(slots.items()):
            assert 1 <= day <= 4 and 1 <= room <= 3 and 0 <= start < end <= 1440
            gap = end - start - 50 * course[i][2]
            if gap:
                out.append(("length", i, gap))
            for j, (day2, room2, s, e) in slots.items():
                if i < j and day2 == day and (room == room2 or conflict(i, j)):
                    overlap = min(e, end) - max(s, start)
                    if overlap > 0:
                        out.append(("overlap", i, j, overlap))
        return set(out)

    old = d["day_room_start_end"]
    assert errors(old) == {("length", 14, 30), ("overlap", 9, 21, 50)}
    assert len(d["repair"]) == 2 and not errors(old | d["repair"])
    print(
        "P005  8 colors optimal. Rows 9 and 21 overlap by 50 min. Row 14 runs 30 min long. Two-row repair passes."
    )


if __name__ == "__main__":
    main()
