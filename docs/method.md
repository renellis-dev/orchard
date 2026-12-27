# How would we know Orchard works?

[简体中文](method.zh-CN.md) · [Orchard](../README.md) · [Discovery](../rounds/02/README.md) · [Knowledge diffusion](../diffusion/README.md) · 22 December 2026

An old algorithm can supply a useful answer in a new setting. An extra visit to the appendix can also dissolve the entire opportunity. Orchard has to be good at both.

Our starting point is Don R. Swanson's [*Undiscovered Public Knowledge* (1986)](https://doi.org/10.1086/601720). Two useful pieces of public knowledge can remain disconnected. Literature-based discovery asks how to find the connection. We want to take a proposed connection through to a calculation that another person can try to break.

## What we mean by a transfer

Suppose a paper says “cover more milk producers with seven collection points.” The phrase suggests a facility-location model. Before searching for algorithms, write down which producers are served by each site. Would adding a second site that serves the same producer double its contribution? Would a closed road invalidate a radius based on straight-line distance? Is the volume at a selected point a proxy for the volume within reach?

Each answer changes the problem. A useful translation preserves both **the decisions a domain expert can make** and **the ordering of those decisions by the original criterion**.

- Map each original feasible decision to the proposed model. Map a solution back and check it against the source tables. If the reverse map fails, the method may still provide a bound.
- Show how values and units correspond. For an optimization equivalence, explain why a better score in one representation always means a better score in the other. Record any constant, scaling, rounding or tie-breaking.
- Name an assumption that could break the correspondence and give the smallest test you can. Treat a relaxation, a stricter variant and a useful approximation as three different claims.

For the [wetlands](../cases/wetlands/README.md), the bridge is the fact that the required land already meets each low target. Delete that observation and a generic image cut can return an infeasible reserve. For [LiH](../cases/lih/README.md), graph coloring captures the number of groups. A state-dependent shot budget requires additional information. The [cold stores](../cases/cold-chain/README.md) show how a single swapped site reverses the ranking.

Discrete optimization is our first test bed because many solutions have small, checkable witnesses. Future domains will need their own evidence standards, especially where validation requires measurements or held-out data.

## A proposed division of labor

These are roles in a research process. Several currently require manual work. We have no unattended discovery service.

| Role | Artifact it should hand over | Reason to stop or revise |
| --- | --- | --- |
| Scout | Versioned source, instance identifier, original result and location of the inputs | A citation alone cannot identify the instance |
| Translator | [Problem card](../CONTRIBUTING.md) with assumptions, decisions, objective and a counterexample | The proposed representation drops a constraint or changes the unit |
| Matcher | Candidate technique, why its prerequisites hold, strongest comparable baseline | A known solution already settles this instance |
| Harvester | Replayed baseline, feasible witness, resource log and all failed attempts | The baseline does not reproduce at the stated precision |
| Critic | Separate checker, prior-art search and tests that could overturn the claim | A witness fails, a stricter baseline wins or prior work matches the result |
| Domain researcher | Judgment on meaning, missing constraints and the appropriate next action | A numerical difference has no practical or scientific significance |

The eventual system should retain each decision with its evidence, dates, versions and costs. When a table changes or an earlier solution surfaces, the affected claims should be reopened. A project can learn from a rejection long after the original search.

### What counts as evidence?

A candidate, a feasible improvement, an optimality proof, a priority claim and a field benefit answer different questions. Track them separately.

- To claim a better score, reproduce the best comparable baseline, preserve the instance and check the proposed decision using the original units.
- To claim an optimum, show a matching bound or a complete enumeration. A strong solver's best incumbent gives only one side.
- To argue novelty, ask someone outside discovery to search for original and translated terms, instance fingerprints, supplements and later versions. Publish the closest match and search date. A search cannot establish absence.
- To claim a field benefit, test the actual downstream measure with a domain expert. A shorter route on a distance table alone cannot establish operating savings.

AI helped identify, implement and check the current examples. Different code paths and repeated runs can still share a bad reading of a table. We reserve “external replication” for work by another research group that obtains the inputs and reconstructs the comparison.

### Translating a question into a theorem

The [arithmetic tensor geometry study](../cases/atg/README.md) illustrates a trap. Its witness uses only signs and groups of indices. The original question allows four arbitrary rational matrices. An exhaustive search over groups would leave that gap open. In this case both shapes that could beat the witness require equality in a rank inequality, and equality forces a reduction to weighted groups.

First check the quantifiers and permitted maps against the source. Then use original coordinates to recompute the small example and a known failure. Finally have Lean check the general statement, including [the equivalence between the two coordinate descriptions](../cases/atg/lean/Bridge.lean). The fidelity of the translation and priority of the result remain questions for independent readers.

### How one result changes the next question

The [Euclidean tensor geometry case](../cases/etg/README.md) illustrates an observe, orient, decide, act loop. Checking later versions removed a planar problem from consideration. Two different cubic graphs on ten vertices had the same proposed value. The solution for Petersen supplied a method, while a bridge in the second graph split the fifteen-site problem into two eight-site ones. We targeted the missing exact bound and asked in advance what would fix the cross distances. Numerical search was followed by integer checks and formal proofs.

The results changed the next question. A positive definite remainder measured how far a placement could deviate from an optimizer. A zero of the mass polynomial determined all cross distances. Together these gave a family of graphs with exact optima and a [uniform stability theorem](../cases/etg/lean/Stability.lean).

## Testing discovery

**Hypothesis.** Given equal access to sources and equal review budgets, structural translation will deliver more verifiable transfers than the [keyword baseline](../pilot/screen.py). The first batch was used while designing the rules. It is training material for this question.

[Round 2](../rounds/02/README.md) tested explicit ranking rules. With equal numbers of review slots the winner depended on the sample, access and endpoint. Structure helped find computable tables in a set of 426 mapping papers. An arithmetic alert and a structural rule picked the same 12 records in the primary pass on a new holdout of 240. Later retrievals and new theorems are separate outcomes.

[Round 3](../rounds/03/README.md) explored ten papers selected for accessible inputs and checkable questions. We counted each primary paper once, even when the objective changed or one construction led to another. The [selection record](../rounds/03/search.zh-CN.md) distinguishes searches, replications and failed improvements. These cases can suggest future tests. Their selection precludes using them to score either ranking rule.

The independent blind experiment below remains a proposal. It calls for independent readers, equal reading time and an explicit audit sample.

1. **Calibrate on withheld cases.** Hide names and solutions of previously documented transfers. Pair each with a near miss where changing just one condition invalidates the method. Record recovery, abstention and false accepts. Keep calibration cases out of the field sample.
2. **Freeze a new pool.** Before scoring, publish the window, sources, inclusion rules, duplicate handling, method versions, budgets, improvement thresholds and tie policy. Exclude known pilot instances and translated duplicates.
3. **Compare two rankings.** Give the same source records to a keyword arm and a structure-first arm. Cap compute, input access and reviewer time equally. Pass the union of the top selections to reviewers without arm names or ranks. Evaluate an overlap once and credit both arms.
4. **Audit the rejects.** Draw a probability sample from the papers neither arm selected, keeping the sampling probabilities. Record unavailable data separately. Blind reviewers to whether a case came from the top or the audit sample.
5. **Measure two things separately.** First count correct, checkable transfers per fixed number reviewed. Then ask how many yield a material same-instance result after baseline, prior-work and subject review. Keep negative and unresolved outcomes in the denominator for each stage and show uncertainty alongside paired differences.

Report the number of verified findings per human review hour, per CPU hour and per unit of spending, with each denominator recorded separately. Time spent on retrieval failures and unsuccessful trials counts. If the structure-first arm only improves plausible-sounding matches, or its advantage disappears under the same budget, revise the translator before expanding the search.

## Measuring the efficiency of knowledge diffusion

[Knowledge diffusion](../diffusion/README.md) has its own sampling units, timing rules and falsifiable questions. Even an already optimal solution can inform a study of adoption. Begin with one method, receiving field and task. Define which versions are equivalent and what counts as an application. Retain negative searches and missed cases.

1. Date method availability and target readiness, including data and compute. Use the later date as the candidate starting point.
2. Track actual use, released code, worked reports, paper comparisons and the dates of applications located through each search separately. Use bounds or mark unknowns when appropriate.
3. Hold the search window and review budget fixed. Compare names, equations, procedures and citations as ways of finding applications. Report days recovered, changes in order and records still missing at the cutoff.
4. When an earlier source turns up, retain the old search output alongside the correction and how it surfaced. Analyze each frozen sample on its own terms.

[Astronomy](../diffusion/data/astronomy.csv), [quantum measurement](../diffusion/data/events.csv) and [forest mapping](../diffusion/data/forestry.csv) illustrate how fields searched, software versions and endpoints change the record. Estimating adoption delays for a broader population requires a representative design and explicit treatment of unobserved uses.
