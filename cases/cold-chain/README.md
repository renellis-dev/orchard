# The seven sites that looked better

[简体中文](README.zh-CN.md) · [Orchard](../../README.md) · P021 · Exploratory check, 19 December 2026

Can a different choice of cold stores handle more milk? A single swap gives two answers. It depends on whose milk you count.

![Two seven-site plans. Swapping H for E raises volume at selected sites, but leaves four demand points outside the service radius.](../../assets/coverage.svg)

## Two readings of the same table

The [study](https://journal.itk.ac.id/index.php/sjt/article/view/8481356) gives a coverage formulation in Eq. 1, then works through values for the selected locations in §3.1. We kept both readings visible. [The input](inputs.json) records volumes and the incidence relation derived from Tables 1–3, with a 3 km inclusive radius and L excluded. For each demand point, its row lists the sites that can reach it. There are 20 points and at most seven sites.

For a set of sites $S$, let $v_i$ be the litres at point $i$ and $N_i$ its list of nearby sites.

- **On site.** Sum $v_i$ for $i$ in $S$.
- **Covered.** Sum $v_i$ once for each $i$ with $N_i \cap S \ne \varnothing$, even if several sites reach it.

| Sites | On site | Covered | Missed |
| --- | ---: | ---: | --- |
| A B C **H** N O R | 12,179 L | 16,597 L | None |
| A B C **E** N O R | 13,084 L | 15,938 L | H I J K |

E adds 1,156 L to the first sum and H removes 251 L. E was already served by C or R. Losing H leaves four points without a nearby site. Their volumes add to 251 + 88 + 237 + 83 = **659 L**.

## Test the interpretation

From the repository root, run `python orchard.py verify cold-chain`. The [checker](verify.py) enumerates all **137,980** subsets of size zero through seven. Of these, **14,451** reach every demand point. The smallest full covers use four sites, with 20 such choices.

Maximizing on-site volume alone uniquely selects ABCENOR. Requiring complete reach first and breaking ties by on-site volume uniquely returns the study's ABCHNOR. That tie-break is our diagnostic. The coverage objective alone has many optima.

**Decision.** Reject the apparent gain of 905 L as an improvement in coverage. Keep this example as a test for future problem translations. A change in radius, candidate list, capacity or assignment rules would need a fresh calculation. The downstream vehicle routing and cold-store capacity questions remain open.
