# What can be checked in Round 3?

[Round 3](README.md) · [中文复核指南](verification.zh-CN.md) · [Recorded Python output](evidence/standard.log) · [Recorded exhaustive runs](evidence/extended.log)

Run the commands below at the root of a clone or an unpacked copy of the repository. Use Python 3.10 or later with assertions enabled. Run the standard checks before the optional searches because they validate the witnesses and search inputs.

## Standard library

```sh
python orchard.py verify round3
python orchard.py verify round3 --full
```

The first command checks the round's [SHA-256 entries](../../evidence.sha256) and executes [verify.py](verify.py) offline. It reconciles the [listing identifiers](evidence/sources.json), the ten primary references, the [case ledger](evidence/attempts.csv) and the [search batch counts](evidence/queries.json) before running the calculations. The second also rejects eight deliberately damaged certificates and an invalid case number in a [temporary copy](checks/negative.py), then [rebuilds the notebook](viewer/build.py) in memory and compares every byte. On the reference Windows machine the ten standard calculations took about 40 seconds in Python 3.12.14. Times vary. No source PDFs, network access or external solver are required.

To isolate a failure, call the round checker directly. This skips the repository's checksum step.

```sh
python -B rounds/03/verify.py 1 2 4 7
python -B rounds/03/verify.py 3 9 10
```

| Case | What the standard command checks | Further review |
| --- | --- | --- |
| [01](notes/01.zh-CN.md) | All 540 triples, the minimum replacement, four paths and the pair inequalities in the bounds | Table II transcription and the path degree argument |
| [02](notes/02.zh-CN.md) | 500 games, two input schedules, five alternatives, both directed travel matrices, [CSV totals](evidence/02-totals.csv), quota extension and individual-team bounds | Solver exclusion for A and B below. Resolve ambiguity in consecutive rematches and check the proposed 227 to 217 minute correction against source data. |
| [03](notes/03.zh-CN.md) | Expand [14,792 witnesses](evidence/03-boards.jsonl), check faces and class digest, and recompute fixed and adaptive [clue bounds](checks/clueproof.py) | Two full traversals below test completeness. The [comparison](evidence/03-check.json) records the earlier comparison with Park's displayed notebook output. |
| [04](notes/04.zh-CN.md) | [13,740 early histories and 11 late patterns](checks/burning.py), capacity calculations and small boundary dimensions | Read the general argument, especially eligibility of earlier reveals. |
| [05](notes/05.zh-CN.md) | Integer arithmetic from 2 to 1,000,000 with 16,345 hits | Check the external geometric formula and the equidistribution argument. |
| [06](notes/06.zh-CN.md) | Reconstruct all 300 rays and 675 bases exactly and check [147 deletion assignments](evidence/06.json) | Rank obstruction at 149 bases and the restricted definition of criticality |
| [07](notes/07.zh-CN.md) | Full sumsets and adjacency counts for 121 even rectangles and four small trades | Uniqueness and odd-side exclusion by induction |
| [08](notes/08.zh-CN.md) | Rebuild 4,429 lines and check the [obstruction to improvement through eight deletions](checks/exchange.py) | The stronger 12-deletion exclusion at equal size needs the C# search. |
| [09](notes/09.zh-CN.md) | [Enumerate normalized colorings](checks/census34.py), compare all 24 templates, test seams and smaller cross sections | Read the passage from unique extensions to all lengths. |
| [10](notes/10.zh-CN.md) | Domination on all 330 states and the [full finite exclusion of 44](checks/token45.py) | Check the three-layer reduction. The C# program below repeats just the eight-point lemma by a different method. |

## Optional solver runs for the baseball schedules

Only these two scripts need OR-Tools. The reference version was 9.14.6206. Use a separate Python environment with that version available. No solver or package is fetched by the checks.

```sh
python -B rounds/03/checks/sports_A.py
python -B rounds/03/checks/sports_B.py
```

Write the eight distances in tenths of a kilometer as dᵢ. The integer score is J = 8 Σ dᵢ² − (Σ dᵢ)². The population standard deviation in kilometers is √J / 80. Home and away rounds follow Table VI in both searches.

- [A](checks/sports_A.py) permits consecutive series with the same home and away teams. Of 301 candidate windows for J below 63, 10 fail the forced-pair checks and 291 are infeasible in CP-SAT. [Recorded search](evidence/02-exactA.log).
- [B](checks/sports_B.py) prohibits consecutive series with the same host and visitor. It recomputes [team bounds](checks/sports_limits.py) and excludes J ≤ 24,896,998. The [initial optimization trace](evidence/02-exactB.log) and the [separate exclusion run](evidence/02-recheckB.log) use the same solver. The released B script repeats the exclusion.

The default limits are 90 seconds per A window and 240 seconds for B. Slower machines can use `python -B rounds/03/checks/sports_A.py 63 600` and `python -B rounds/03/checks/sports_B.py 900`. An interruption, an unknown status or a feasible incumbent alone leaves the exclusion unresolved. No independently checkable SAT proof trace is supplied.

## Optional exhaustive searches and cross-check

PowerShell 7.3+ with .NET 7+ compiles the included C# code in process. The reference environment used PowerShell 7.7.0 and .NET 11.0. The script creates a fresh temporary directory, prints its location and leaves the results there for inspection. Point `-Python` at a Python executable if `python` is unavailable. The first line runs all three parts. The remaining lines select a single part. Allow tens of minutes depending on hardware.

```sh
pwsh -NoProfile -File ./rounds/03/checks/full.ps1 -Threads 4 -Python python
pwsh -NoProfile -File ./rounds/03/checks/full.ps1 -Case 3 -Threads 4 -Python python
pwsh -NoProfile -File ./rounds/03/checks/full.ps1 -Case 8 -Python python
pwsh -NoProfile -File ./rounds/03/checks/full.ps1 -Case 10 -Python python
```

- **03** [Count.cs](checks/Count.cs) and [Recensus.cs](checks/Recensus.cs) traverse 256 normalized corner cases in different orders. [check_full.py](checks/check_full.py) compares case counts, the first traversal's total node count and the multiset of witnesses from the second traversal.
- **08** [Trade.cs](checks/Trade.cs) searches exchanges of sizes 1 through 12 and compares visit counts with [the recorded search](evidence/trade.json). Case 08 in the standard verifier reconstructs the input lines from pairs of points.
- **10** [Turan8.cs](checks/Turan8.cs) recomputes the eight-point minimum 2f+h = 39 with scalar tables.

## Offline notebook

Open [notebook.zh-CN.html](notebook.zh-CN.html) locally in a browser. The first command below compares the generated page with the file in the repository. The second intentionally replaces it. The [example builder](viewer/examples.py) derives the 3,222 compact representatives from the published potentials and compares the full set of 154,656 oriented figures before embedding them.

```sh
python -B rounds/03/viewer/build.py --check
python -B rounds/03/viewer/build.py
```

## What a pass means

The checks cover calculations on the supplied inputs. A checksum detects changes relative to this checkout and carries no external signature. A second program by the same AI assistant can share the first program's assumptions. Independent transcription, subject review and priority checks remain open. For a correction, include a [source version](evidence/sources.json), commit, case number and the smallest example that exhibits the discrepancy.
