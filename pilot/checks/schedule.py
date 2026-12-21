# SPDX-License-Identifier: MIT
"""P002. Verify the fixtures and recompute both metrics on three fixed schedules."""

import json
import math
from collections import Counter, defaultdict
from itertools import combinations, product
from pathlib import Path

DATA = Path(__file__).resolve().parents[1] / "data"


def require(ok, reason):
    if not ok:
        raise ValueError(reason)


GROUPS = "ABCDEFGHIJKL"
DAY = [11] * 2 + [12] * 2 + [13] * 4 + [14] * 4 + [15] * 4 + [16] * 4 + [17] * 4
DAILY = {d: (2 if d <= 12 else 4 if d <= 23 else 6) for d in range(11, 28)}
HOSTS = {
    1: (11, "Mexico_City"),
    3: (12, "Toronto"),
    4: (12, "Inglewood"),
    26: (18, "Guadalajara"),
    27: (18, "Vancouver"),
    32: (19, "Seattle"),
    53: (24, "Mexico_City"),
    51: (24, "Vancouver"),
    59: (25, "Inglewood"),
}


def constraints(slots, games, coords):
    require(set(slots) == set(games), "1: match set")
    workload = Counter()
    calendar = Counter()
    per_stadium = defaultdict(list)
    team_round = {}
    same_day = defaultdict(set)
    threads = defaultdict(list)
    for mid, (day, venue) in sorted(slots.items()):
        rnd = (mid - 1) // 24 + 1
        g = games[mid][0][0]
        require(venue in coords and type(day) is int, "unknown venue or date")
        require(
            day in {1: range(11, 18), 2: range(18, 24), 3: range(24, 28)}[rnd],
            "1: round window",
        )
        calendar[day] += 1
        workload[venue] += 1
        per_stadium[venue].append(day)
        if day not in [11, 12, 13] and mid not in [3, 4, 6, 8]:
            same_day[g, rnd].add(day)
        threads[g, g + "1" in games[mid]].append(day)
        for team in games[mid]:
            require((team, rnd) not in team_round, "7–8: repeated team in round")
            team_round[team, rnd] = (day, venue)
    require(dict(calendar) == DAILY, "2: daily counts")
    require(all(3 <= workload[v] <= 5 for v in coords), "3: venue totals")
    require(all(len(ds) == 1 for ds in same_day.values()), "4: partner dates")
    for venue, days in per_stadium.items():
        # Equation 5a: d_1,...,d_13 are starting dates June 11 through June 23,
        # including transition windows ending on June 24 and June 25.
        for d in range(11, 24):
            require(sum(d <= k <= d + 2 for k in days) <= 1, f"5a: {venue} at {d}")
        for d in range(24, 27):
            require(sum(d <= k <= d + 1 for k in days) <= 1, f"5b: {venue} at {d}")
    for thread, (d1, d2, d3) in threads.items():
        require(5 <= d2 - d1 <= 7 and 4 <= d3 - d2 <= 6, f"6: thread {thread}")
    require(len(team_round) == 144, "8: team-round completeness")
    actual_gaps = [
        (team_round[t, 2][0] - team_round[t, 1][0], team_round[t, 3][0] - team_round[t, 2][0])
        for t in sorted({a for a, r in team_round})
    ]
    require(all(5 <= g <= 7 and 4 <= h <= 6 for g, h in actual_gaps), "per-team rest")
    require(all(slots[n] == required for n, required in HOSTS.items()), "host fixtures")
    require([slots[i][0] for i in range(1, 25)] == DAY, "5.1 R1 anchoring")
    return {
        "matches": len(slots),
        "teams": len(actual_gaps),
        "threads": len(threads),
        "team_rounds": len(team_round),
        "host_slots": len(HOSTS),
        "date_counts": dict(sorted(calendar.items())),
        "stadium_loads": dict(sorted(workload.items())),
        "team_gaps_12": dict(Counter(g for g, h in actual_gaps)),
        "team_gaps_23": dict(Counter(h for g, h in actual_gaps)),
    }


def team_metrics(places, fixtures, loc, zones):
    # A spherical 3-vector calculation independent of the notebook's haversine formula.
    def vec(v):
        lat, lon = map(math.radians, loc[v])
        return math.cos(lat) * math.cos(lon), math.cos(lat) * math.sin(lon), math.sin(lat)

    def distance(p, q):
        a, b = vec(p), vec(q)
        return 2 * 3958.8 * math.atan2(math.dist(a, b), math.dist(a, [-x for x in b]))

    def haversine(p, q):
        a, b = map(math.radians, loc[p])
        c, d = map(math.radians, loc[q])
        return 7917.6 * math.asin(
            math.sqrt(
                math.sin((a - c) / 2) ** 2
                + math.cos(a) * math.cos(c) * math.sin((b - d) / 2) ** 2
            )
        )

    itinerary = defaultdict(dict)
    group_venues = defaultdict(list)
    for n, v in sorted(places.items()):
        rnd = (n - 1) // 24 + 1
        group_venues[fixtures[n][0][0], rnd].append(v)
        for t in fixtures[n]:
            itinerary[t][rnd] = v
    rows = []
    for t, it in sorted(itinerary.items()):
        route = [it[r] for r in (1, 2, 3)]
        legs = [distance(a, b) for a, b in zip(route, route[1:])]
        zones_crossed = [int(zones[a] != zones[b]) for a, b in zip(route, route[1:])]
        rows.append(
            {
                "team": t,
                "venues": route,
                "legs": legs,
                "miles": math.fsum(legs),
                "crossings": zones_crossed,
            }
        )
    total = math.fsum(row["miles"] for row in rows)
    transitions = [sum(x["crossings"][r] for x in rows) for r in (0, 1)]
    # Two consecutive match pairs within a four-team round robin induce K2,2.
    # All 4 ordered venue pairs are used exactly once, independently of IDs.
    cross_check = math.fsum(
        haversine(a, b)
        for g in GROUPS
        for r in (1, 2)
        for a, b in product(group_venues[g, r], group_venues[g, r + 1])
    )
    require(abs(total - cross_check) < 1e-8, "distance check")
    groups = {g: math.fsum(x["miles"] for x in rows if x["team"][0] == g) for g in GROUPS}
    return {
        "miles": total,
        "cross_check_miles": cross_check,
        "time_zone_changes": sum(transitions),
        "tz_by_leg": transitions,
        "maximum_team_miles": max(x["miles"] for x in rows),
        "group_totals": groups,
        "teams": rows,
    }


def evaluate(slots, games, coords, zones):
    metrics = team_metrics({m: v for m, (d, v) in slots.items()}, games, coords, zones)
    return {**metrics, "checks": constraints(slots, games, coords)}


if __name__ == "__main__":
    doc = json.loads((DATA / "schedule.json").read_text(encoding="utf8"))
    coords = doc["coordinates"]
    games = {int(k): tuple(v) for k, v in doc["matches"].items()}
    expected = {tuple(g + i for i in pair) for pair in combinations("1234", 2) for g in GROUPS}
    require(
        len(coords) == 16 and set(games.values()) == expected and len(games) == 72,
        "group stage",
    )
    for name, mi, z in [
        ("baseline", 30860.73, 4),
        ("same_zone_count", 29851.08, 4),
        ("distance_only", 29552.12, 6),
    ]:
        result = evaluate(
            dict(enumerate(map(tuple, doc[name]), 1)), games, coords, doc["time_zones"]
        )
        require(
            round(result["miles"], 2) == mi and result["time_zone_changes"] == z,
            "unexpected total",
        )
    print(
        "P002  Feasible (miles, zone changes): (30860.73, 4), (29851.08, 4), (29552.12, 6). Prior art recorded."
    )
