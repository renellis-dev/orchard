# SPDX-License-Identifier: MIT
"""P009. Score printed wind-farm layouts and a replacement for scenario two."""

import json
import math
from itertools import combinations
from pathlib import Path

DATA = Path(__file__).resolve().parents[1] / "data"


def require(ok, reason):
    if not ok:
        raise ValueError(reason)


EPS_GRID = [0, 1e-12, 1e-9, 1e-6, 1e-3]


def points(rows, transform="xy"):
    require(len(rows) == 10, "Row count must be 10")
    positions = []
    for n, row in enumerate(rows):
        require(all(type(c) == int and 1 <= c <= 10 for c in row), "Bad column")
        for c in row:
            x, y = 200 * c - 100, 1900 - 200 * n
            axes = {"x": x, "y": y, "X": 2000 - x, "Y": 2000 - y}
            positions.append(tuple(axes[ch] for ch in transform))
    require(
        positions and len(positions) == len(set(positions)),
        "Empty or repeated turbine locations",
    )
    return positions


def acos(value):
    return math.acos(max(-1.0, min(1.0, value)))


def fraction(r, wake, d, formula):
    """Eq. (10); Eq. (11) prints two identical factors under the radical."""
    if d >= r + wake:
        return 0.0, "none"
    if d <= wake - r:
        return 1.0, "full"
    angle_a = acos((d * d + r * r - wake * wake) / (2 * d * r))
    angle_b = acos((d * d + wake * wake - r * r) / (2 * d * wake))
    if formula == "paper":
        third = r - d + wake
        area = (
            r * r * angle_a
            + wake * wake * angle_b
            - math.sqrt((r + wake + d) * (r + wake - d) * third * (d + r - wake)) / 2
        )
    elif formula == "circle":
        # Two circular segments, including angles >pi/2 at one centre.
        def segment(radius, angle):
            return radius * radius * (angle - math.cos(angle) * math.sin(angle))

        area = segment(r, angle_a) + segment(wake, angle_b)
    else:
        raise ValueError(formula)
    return area / (math.pi * r * r), "partial"


def sector(data, pts, angle, speed, formula):
    # Use pair displacement projected onto the direction vectors of Eq. (4).
    a = math.radians((angle + 90) % 360)
    cos, sin = math.cos(a), math.sin(a)
    r, k = data["diameter"] / 2, data["decay"]
    induction = 1 - math.sqrt(1 - data["thrust"])
    deficits, partial_fractions = [], []
    full = 0
    for x, y in pts:
        squares = []
        for u, v in pts:
            dx = (x - u) * cos - (y - v) * sin
            if dx <= 1e-9:
                continue
            dy = abs((x - u) * sin + (y - v) * cos)
            delta = induction / (1 + k * dx / r) ** 2
            lam, regime = fraction(r, r + k * dx, dy, formula)
            if regime == "partial":
                partial_fractions.append(lam)
            full += int(regime == "full")
            squares.append((lam * delta) ** 2)
        deficits.append(min(1.0, math.sqrt(math.fsum(squares))))
    constant = 0.5 * data["density"] * data["efficiency"] * math.pi * r * r / 1000
    output = math.fsum(constant * (speed * (1 - loss)) ** 3 for loss in deficits)
    ideal = constant * speed**3 * len(pts)
    return {
        "direction": angle,
        "speed": speed,
        "kw": output,
        "unwaked_kw": ideal,
        "full": full,
        "partial": len(partial_fractions),
        "fraction_range": [min(partial_fractions), max(partial_fractions)]
        if partial_fractions
        else [],
    }


def evaluate(data, scenario, pts, formula="paper", normalized=True, detail=False):
    n = len(pts)
    require(1 <= n <= 100 and (len(scenario["direction"]) == 1 or n == 35), "Turbine count")
    spacing = min((math.dist(p, q) for p, q in combinations(pts, 2)), default=None)
    require(spacing is None or spacing >= 5 * data["diameter"], "Min spacing violated")
    weights = scenario["probability_pct"]
    prob = math.fsum(weights)
    denom = prob if normalized else 100
    sectors = [
        sector(data, pts, a, s, formula)
        for a, s in zip(scenario["direction"], scenario["speed"], strict=True)
    ]

    def expectation(key):
        return math.fsum(w * s[key] for s, w in zip(sectors, weights, strict=True)) / denom

    output, ideal = expectation("kw"), expectation("unwaked_kw")
    cost = n * (2 + math.exp(-data["cost_decay"] * n * n)) / 3
    report = {
        "n": n,
        "min_distance": spacing,
        "cost": cost,
        "power_kw": output,
        "coe_limit": cost / output,
        "eff_to_unwaked_pct": 100 * output / ideal,
        "partial_pairs": sum(s["partial"] for s in sectors),
        "power_gap_to_figure_kw": output - scenario["figure_kw"],
        "rounds_to_figure": abs(output - scenario["figure_kw"]) < 0.005,
        "coe_gap_to_table": cost / output - scenario["table_coe"],
        "rounds_to_table_coe": abs(cost / output - scenario["table_coe"]) < 0.00000005,
    }
    if detail:
        report.update(
            sectors=sectors,
            unnormalized_mass_pct=prob,
            normalized=normalized,
            epsilon_coe=[[e, cost / (output + e)] for e in EPS_GRID],
        )
    return report


if __name__ == "__main__":
    data = json.loads((DATA / "wind.json").read_text(encoding="utf8"))
    samples = data["scenarios"]
    scores = [evaluate(data, row, points(row["rows"])) for row in samples]
    require(
        [v["rounds_to_figure"] for v in scores] == [True, True, False],
        "baseline agreement changed",
    )
    proposal = evaluate(data, samples[1], points(data["second_layout"]))
    gain = 100 * (1 - proposal["coe_limit"] / scores[1]["coe_limit"])
    require(
        round(gain, 3) == 0.503 and round(proposal["power_kw"], 3) == 7440.286, "second layout"
    )
    print(
        f"P009  Scenario 2 cost per unit energy falls {gain:.3f}%. Scenario 3 fails baseline reproduction."
    )
