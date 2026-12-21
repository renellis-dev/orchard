# SPDX-License-Identifier: MIT
"""P007. Verify cutting patterns, integer lower bounds and the conditional waste caps."""

import itertools
import json
import math
from fractions import Fraction
from pathlib import Path

DATA = Path(__file__).resolve().parents[1] / "data"


def require(ok, reason):
    if not ok:
        raise ValueError(reason)


# lengths and counts directly transcribed from publisher PDF p. 15.
inputs = {
    20: ([312, 476, 389, 434, 354, 421, 367], [45, 32, 58, 14, 27, 49, 38]),
    15: (
        [312, 456, 589, 247, 365, 478, 523, 291, 434, 376],
        [54, 67, 89, 32, 41, 98, 73, 45, 85, 60],
    ),
    8: (
        [
            434,
            245,
            514,
            505,
            228,
            484,
            494,
            538,
            478,
            318,
            293,
            373,
            345,
            387,
            320,
            479,
            429,
            560,
        ],
        [89, 75, 76, 73, 34, 50, 30, 68, 30, 81, 88, 91, 92, 72, 47, 71, 92, 71],
    ),
}
stocks = (9, 12, 16)
# (paper purchase, counts for each stock, waste cm for each stock), Table 11.
table = {
    20: (1025, [1, 26, 44], [3, 71, 383]),
    15: (2813, [1, 19, 161], [1, 206, 835]),
    8: (5043, [3, 26, 294], [42, 8, 258]),
}
# The following candidates were discovered via linear relaxations and checked exactly.
# (denominator, numerator vector of demand prices). Each pattern must cost at least its price.
dual0 = {
    20: (10, [32, 47, 39, 43, 36, 42, 37]),
    15: (55, [169, 252, 330, 136, 200, 264, 286, 160, 240, 207]),
    8: (
        225,
        [
            979,
            552,
            1164,
            1136,
            498,
            1088,
            1108,
            1218,
            1076,
            716,
            660,
            840,
            776,
            866,
            720,
            1080,
            964,
            1260,
        ],
    ),
}
dual_tight = {
    20: (3, [24, 0, 12, 4, 16, 8, 16]),
    15: (55, [168, 252, 332, 136, 200, 264, 284, 160, 240, 208]),
    8: (15, [65, 36, 78, 76, 32, 72, 74, 82, 72, 48, 44, 56, 52, 58, 48, 72, 64, 84]),
}
# Minimum feasible per-piece waste cap for the optimal purchase; second dict adds
# the extra (non-primary) condition that stock counts and loss totals match Table 11.
thresholds = {20: 40, 15: 12, 8: 8}
matched_thresholds = {20: 40, 15: 22, 8: 17}
farkas15 = [32, -1, -32, 4, 15, 0, 15, 7, -3, 4, -20, -9, -32, 3, 1, 5]


def dot(a, b):
    return sum(u * v for u, v in zip(a, b, strict=True))


def patterns(d):
    lengths = inputs[d][0]

    # DFS of nondecreasing index sequences. Every positive-length cut uses up capacity.
    def rec(start, unused, counts):
        for j in range(start, len(lengths)):
            rest = unused - lengths[j]
            if rest < 0:
                continue
            counts[j] += 1
            yield (stock, tuple(counts), rest)
            yield from rec(j, rest, counts)
            counts[j] -= 1

    for stock in stocks:
        yield from rec(0, 100 * stock, [0] * len(lengths))


def verify_witness(d, plan, cap, exact_aggregates):
    lengths, q = inputs[d]
    target, N, W = table[d]
    pieces = [0] * len(q)
    purchase = [0] * 3
    waste = [0] * 3
    for row in plan:
        n = row["frequency"]
        l = row["stock_m"]
        s = stocks.index(l)
        c = row["outputs"]
        rem = l * 100 - dot(lengths, c)
        require(
            type(n) == int
            and n > 0
            and sum(c) > 0
            and all(type(v) == int and v >= 0 for v in c),
            "pattern counts",
        )
        require(0 <= rem <= cap and rem == row["left_cm"], "length or waste")
        pieces = [p + v * n for p, v in zip(pieces, c)]
        purchase[s] += n
        waste[s] += n * rem
    require(pieces == q and dot(purchase, stocks) == target, "quantity or objective")
    if exact_aggregates:
        require(purchase == N and waste == W, "Table 11 stock detail")
    return purchase, waste


def verify(d, item):
    lengths, q = inputs[d]
    target, N, W = table[d]
    require(
        dot(q, lengths) + sum(W) == target * 100 == dot(N, stocks) * 100, "aggregate totals"
    )
    # Equality of measured consumption to total required material implies zero
    # overproduction for the Table 11 detail check, even though (2) allows >=.
    cap = thresholds[d]
    cap_m = matched_thresholds[d]
    witness = verify_witness(d, item["minimum_cap_plan"], cap, False)
    matched = verify_witness(d, item["table11_plan"], cap_m, True)
    allp = list(patterns(d))

    def bound(row, maxloss):
        den, pr = row
        require(min(pr) >= 0, "negative demand price")
        slack = {
            k: min(
                (k * den - dot(a, pr) for s, a, w in allp if s == k and w <= maxloss),
                default=None,
            )
            for k in stocks
        }
        require(
            all(v is None or v >= 0 for v in slack.values()),
            "bad price for some feasible pattern",
        )
        return Fraction(dot(pr, q), den), {
            k: Fraction(v, den) for k, v in slack.items() if v is not None
        }

    low, _ = bound(dual0[d], 1600)
    require(math.ceil(low) == target, "integer purchase lower bound")
    restricted, slack = bound(dual_tight[d], cap - 1)
    if d == 8:
        # 9a+12b+16c=5043 => a ≡ 3 mod 4. At least three 9m rods.
        require(target % 4 == 3 and restricted + 3 * slack[9] > target, "short rod congruence")
    else:
        require(restricted > target, "minimum cap lower bound")
    if d == 15:
        # certificate for the stricter experiment matching every stock row in Table 11:
        # no nonnegative combination can have negative dot product.
        def features(s, a, w):
            m = [int(s == k) for k in stocks]
            return [*a, *m, *[w * t for t in m]]

        require(
            all(dot(features(s, a, w), farkas15) >= 0 for s, a, w in allp if w <= cap_m - 1),
            "Farkas ray invalid",
        )
        require(dot(q + N + W, farkas15) == -8, "wrong data projection")
    if d == 8:
        vals = {w for s, a, w in allp if s == 9 and w < cap_m}
        require(
            all(sum(x) != W[0] for x in itertools.product(vals, repeat=N[0])),
            "9m losses exclusion",
        )
    return dict(
        patterns=len(allp),
        required_cm=dot(q, lengths),
        waste_cm=sum(W),
        purchase_m=target,
        lower_m=str(low),
        min_cap_cm=cap,
        lower_one_cm_less=str(restricted),
        min_9m_slack_one_cm_less=str(slack.get(9, "NA")),
        stock_counts_primary=witness[0],
        waste_by_stock_primary=witness[1],
        matched_cap_cm=cap_m,
        stock_counts_matched=matched[0],
        waste_by_stock_matched=matched[1],
    )


if __name__ == "__main__":
    proof = json.loads((DATA / "cutting.json").read_text(encoding="utf8"))
    checks = [verify(d, proof[str(d)]) for d in inputs]
    print(
        "P007  Verified minima (m), and minimum supported waste caps (cm):",
        [(c["purchase_m"], c["min_cap_cm"]) for c in checks],
    )
