# How many measurement settings does this LiH instance need?

[简体中文](README.zh-CN.md) · [Orchard](../../README.md) · Follow-up study, 19 December 2026

**22 December follow-up** · [Prior work, deletion threshold, load and multiple copies](../../rounds/02/README.md#lithium-hydride) · [Reproduce](../../rounds/02/verification.md)

**Exactly 17 under full commutation.** [Table 6, p. 18 of Zahariev and Glezakou, v2](https://arxiv.org/pdf/2607.16869v2#page=18) reports a numerical lower bound giving 16 after rounding up, and a construction with 18 groups. For the 630 nonidentity Pauli words in [their public input](lih_jw.json), we give two partitions into 17 groups and rule out 16. The new lower bound uses finite combinatorics.

## From a lab question to a graph

Write down one vertex per Pauli word. Join two vertices if their words anticommute. We get **76,272 edges**. A group that can be measured in a common basis has no internal edge. Assigning one color per group makes a proper graph coloring. Overlap cannot help the group count because repeated occurrences can be removed. An identity term can go anywhere.

We allow general commuting groups and entangling Clifford gates. A stricter requirement of qubit-wise commutation changes the graph. Removing symmetries or accepting approximations can change the input.

| What needs checking | Evidence |
| --- | --- |
| Can 17 groups suffice? | [First partition](group17.txt) and [HF-rearranged partition](reference17.txt), each with every word exactly once. [Gate lists](settings.json) explicitly diagonalize both and the [published 18 groups](published18.txt). |
| Could 16 suffice? | A [proof on 424 of the original words](proof.md) forces the structure of every putative 16-coloring, then rules it out. A proof by hand in [English](hand-proof.md) and [Chinese](proof.zh-CN.md) reduces the last step to counting triangles. |
| What if the verifier has a bug? | A [second implementation](crosscheck.py) constructs the witness in the opposite direction and counts without fixing a permutation. Four deliberately corrupted examples test the [first checker](verify.py). Both implementations belong to this project. |

Run from the repository root with Python 3.10 or newer, with assertions enabled.

```sh
python orchard.py verify lih --full
```

The [expected output](expected.txt) covers the first checker. It reads the original bytes and recomputes the graph, 52 circuit conjugations at the group level, and the lower-bound enumeration. In the gate lists, the first letter has index zero. Apply H, S and CX in listed order, with control first. The signed strings represent U P U† with all-to-all connectivity. The CX totals of 213, 196 and 198 are feasible counts under our elimination rule.

## A smaller group count can cost more shots

For a Hartree–Fock reference state, the first 17-group partition **increases** the ideal sampling proxy from 0.389693 to 0.506758. Rearranging the groups with reference-state covariances changes that result again.

| Partition | Groups | Ground state | Hartree–Fock | Maximally mixed |
| --- | ---: | ---: | ---: | ---: |
| Published | 18 | 0.904700 | 0.389693 | 20.673755 |
| First witness | 17 | 0.874088 | 0.506758 | 21.773636 |
| Published, rearranged using HF | 18 | 0.765803 | 0.287984 | 20.566445 |
| Witness, rearranged using HF | 17 | 0.673572 | 0.272281 | 25.018825 |
| Coefficient-ordered sorted insertion | 41 | 0.690859 | 0.414556 | 6.379582 |

Smaller values are better. For independently estimated groups of variances Vᵢ, continuous optimal allocation gives ε²M = (∑ᵢ √Vᵢ)². Equal allocation gives K∑ᵢ Vᵢ for K groups. See [Crawford et al.](https://arxiv.org/abs/1908.06942). We ignore variance estimation overhead, integer rounding, connectivity, gate noise and preparation error. We make no claim of variance optimality.

With NumPy installed, run `python cases/lih/diagnostic.py` separately. This checks [36 rows](diagnostic.csv) covering [nine partitions](partitions.json) and four states, including an equal positive superposition of 225 determinants. It solves in the four-electron sector with two electrons of each spin, checks the full-space residual, and retains the full 4,096-dimensional action for group variances. The identity shift drops out. Colors are zero-based in input key order.

## Provenance and limits

Federico Zahariev and Vassiliki-Alexandra (Vanda) Glezakou, 2026, [Certified Optimal Measurement Reduction over Quantum Context Landscapes: Reproducibility Deposit](https://zenodo.org/records/23202274), DOI 10.5281/zenodo.23202274, [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). See the [upstream notice](SOURCE-LICENSE). Two archive members are included byte for byte.

- `ccf_deposit/code/data/lih_jw.json` is [the input](lih_jw.json).
- `ccf_deposit/studies/xrank_and_cover_checks/results/lih_cover/lih_cover_best.txt` is renamed [published18.txt](published18.txt).

We checked the selected members' CRCs and [recorded their SHA-256 hashes](../../evidence.sha256). The entire archive was not rehashed. The new partitions, circuits, arguments and diagnostics are Orchard analyses. The targeted [prior-art search](../../pilot/prior-search.json) is incomplete. The result concerns this fixed support, remains open to external review and establishes no priority claim.
