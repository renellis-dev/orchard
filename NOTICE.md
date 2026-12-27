# Attribution and reuse · 署名与复用

[Orchard](README.md) · [果园](README.zh-CN.md)

Copyright © 2026 Orchard contributors.

- **Original software** in this repository is licensed under the [MIT License](LICENSE). This includes the command line, numerical checkers, solver and screening code.
- **Original writing and illustrations** are licensed under [Creative Commons Attribution 4.0 International](https://creativecommons.org/licenses/by/4.0/) ([legal code](https://creativecommons.org/licenses/by/4.0/legalcode.en)). This covers Orchard's original research notes, proofs, screening commentary and diagrams. Credit Orchard contributors, link the source and license, and indicate changes.
- **Source materials** retain their own terms. Article titles, identifiers, reported measurements and recorded inputs are attributed below. The project licenses above grant no additional rights in third-party material. When reusing case data, check the source for the terms applicable to that material.

果园原创代码按 [MIT](LICENSE) 授权。原创文稿、证明、筛选评语和图示按 [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/deed.zh-hans) 授权。复用文稿请注明 Orchard contributors、原文链接、许可和改动。第三方研究、数据和元数据按各自来源的条款处理，果园不代原作者另行授权。

Suggested credit for a figure or text excerpt, with the actual commit substituted for `<commit>` and any changes described separately.

> Orchard contributors (2026). [Orchard · 果园](https://github.com/renellis-dev/orchard), commit `<commit>`. [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).

For a scientific result please also cite the original study, input version and checker path. See [CITATION.cff](CITATION.cff). AI tools assisted with screening, coding, verification and writing. Source citations imply no endorsement of the Orchard analysis.

## Arithmetic tensor geometry · 算术张量几何

The [module](cases/atg/README.md) studies questions from Tokuhiro Eto, [*The Integers We Thought We Knew*, Hexagon 2612.04265v1](https://hexagonmath.org/2612.04265v1), §7.6 and Appendix C. It adapts the readable-label inequality and square construction from OpenAI, [*Arithmetic tensor geometry*](https://github.com/openai/math/tree/main/preprints/Arithmetic-tensor-geometry-December-11-2026), Corollary 4.1 and §7.1. The extension to blocked comparison cites OpenAI, [*Adelic comparison for tensors and Hodge filtrations*](https://github.com/openai/math/tree/main/preprints/Adelic-comparison-for-tensors-and-Hodge-filtrations-December-11-2026), Definition A.2 and Lemma A.3. Both OpenAI releases are dated 11 December 2026 in the repository.

Orchard's original Lean and Python sources are covered by the project software license. The explanatory proofs, Typst manuscript and diagram follow the writing and illustration terms above. Upstream papers, programs and binaries are excluded. [Lean](https://github.com/leanprover/lean4/tree/v4.19.0) and [mathlib](https://github.com/leanprover-community/mathlib4/tree/v4.19.0) are separate dependencies for formal verification. The numerical witness and the verification records are Orchard outputs.

[算术张量几何模块](cases/atg/README.zh-CN.md)使用上述公开论文的问题、定义和方法。[原文定位](cases/atg/sources.zh-CN.md)区分原有结果和本研究的推导。新写的 Lean 与 Python 程序沿用项目代码许可，证明文稿、排印稿和图示沿用文稿许可。仓库只给出上游文献与工具链的链接和版本。

## Euclidean tensor geometry · 欧氏张量几何

The [cubic bridge study](cases/etg/README.md) uses the price calculus and curvature theorem from OpenAI's [Euclidean geometry preprint](https://github.com/openai/math/tree/main/preprints/Euclidean-geometry-in-the-asymptotic-spectrum-of-tensors-November-24-2026). The problem, grouping value and conditional tensor bounds come from [T. S. Tomar](https://hexagonmath.org/pdf/2612.00226v8). The five triples, local benchmark and small-order classification come from [P. Lepiarz](https://hexagonmath.org/pdf/2612.02049v1). We adapted the mathematical split inequality and quadratic certification strategy of [J. Bronder](https://hexagonmath.org/pdf/2612.03183v1). See the [source notes](cases/etg/sources.zh-CN.md) for the mass bound of H. Zhou and further dependencies.

[桥图模块](cases/etg/README.zh-CN.md)提供此次计算的整数权重和新写的验证程序。核验用 Lean 4.19.0 与 mathlib v4.19.0，重放程序沿用果园四方提取工程的做法。稿件、排印源文件和原图按本项目 CC BY 4.0 条款署名。两个张量几何模块所附 PDF 都是果园自己的研究稿。未分发上游论文、证明库或第三方证书。

## Round 3 · 第三轮的文献、输入与证据

The [case index](rounds/03/README.md), [version record](rounds/03/evidence/sources.json) and [search notes](rounds/03/search.zh-CN.md) identify each source. The numerical inputs include settings transcribed from Ma et al. (Table II), stadium costs and fixtures from Jeong et al. (Tables II–VII), the 120-cell coordinates specified by Waegell and Aravind and the grid instance from Nishida (Appendix A). Original sources retain their own terms. The round links to third-party articles, proofs and programs without bundling them.

Park had recorded the order-six count in [OEIS A391236](https://oeis.org/A391236). The distributed potential vectors come from Orchard's traversals. The [comparison record](rounds/03/evidence/03-check.json) identifies the displayed output of [Park's notebook](https://github.com/gwahak/mathematics/blob/master/A391236/trihexagonal_magic_figure_order6.ipynb) used for comparison. Cases 04 and 05 credit the existing [fixed-capacity result](https://the-omega-institute.github.io/trureturing-mdbook/Blueprint/D5/S3/Combinatorics/Graph/Hypercube/LiminalBurningFixedCapacity.html) and [three-piece formula](https://the-omega-institute.github.io/trureturing-mdbook/Blueprint/D5/S3/Geometry/Polygons/Roldan/Main.html). [OR-Tools](https://github.com/google/or-tools) is an optional separate dependency.

[第三轮账本](rounds/03/evidence/attempts.csv)按题记录原文位置、改动的目标与复核边界。原始文献、外部笔记本和第三方软件各自沿用原有条款。六阶幻图的势值由本项目枚举得到。原创验证器和网页程序按项目代码许可复用，原创论证与图示按文稿许可复用。离线网页内的附件沿用各自来源的条款。

## Redistributed inputs

| Material | Credit and terms | Changes |
| --- | --- | --- |
| [LiH](cases/lih/README.md) | Federico Zahariev and Vassiliki-Alexandra (Vanda) Glezakou. [Certified Optimal Measurement Reduction over Quantum Context Landscapes: Reproducibility Deposit](https://doi.org/10.5281/zenodo.23202274), 7 October 2026. [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). [Original notice](cases/lih/SOURCE-LICENSE). | Two original data files, one renamed. Further groupings, circuit records and diagnostics are new analyses of the same support. |
| [Yellow River Delta](cases/wetlands/README.md) | Liehui Zhi, Xue Li, Xiaowen Li, Tiantian Ma, Weihua Guo, Baoshan Cui and Dawei Wang. [An integrated strategy maximises cobenefits of conservation and restoration for ecosystem services in coastal wetlands](https://doi.org/10.5281/zenodo.18634553), 13 February 2026. [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). | Four input tables unchanged. Seven configuration fields excerpted in [archive.json](cases/wetlands/data/archive.json). New target scenarios, flows and membership tables are Orchard calculations. |

## Primary and exploratory sources

[Search ranks](pilot/search.csv) and identifiers come from the Crossref title search. [Titles and publication dates](pilot/index.csv) include targeted publisher lookups. The [screening notes](pilot/screening.zh-CN.csv) and [pilot report](pilot/README.md) locate the relevant equations, tables, figures and supplemental sources. The numerical checks use factual parameters, incidence relations, anonymized constraints, reconstructed graph instances and our computed witnesses. The repository excludes publisher PDFs, article prose, abstracts, third-party source programs and original figures.

| ID | Original study, 2026 | Material used in the check |
| --- | --- | --- |
| P001 | [Dachen Wang et al.](https://doi.org/10.3390/agronomy16020272) | Point-pair intervals computed from the 30-point [workbook](https://github.com/JCDW123/Path-planning-for-a-Cartesian-apple-harvesting-robot-using-the-improved-grey-wolf-optimizer/tree/7b915df2a6da32827d857005ac6a982a1d87875e), tour orders read from the figure |
| P002 | [Rogelio Gutierrez, Igor Cardoso and Hamidreza Validi](https://doi.org/10.1007/s11590-026-02320-x) | [Model inputs and fixtures](https://github.com/hamidrezavalidi/FIFA_World_Cup_2026/tree/de630611aa8de6047ce4d52237527f907f07bdc4), score comparisons with [Kondo, Soh and Banbara](https://github.com/banbaralab/cpaior2027-drs-supplemental-materials/tree/e09304d75bc7df06717e6b982d431f21dba6cf83) |
| P003 | [María del Rosario Ingaramo and Federico Marangoni](https://doi.org/10.30972/fac.3619063) | Occurrence sets by species and candidate cell numbers |
| P004 | [Dody Chandrahadinata and Magvira Apriliani Syadiah](https://doi.org/10.33364/kalibrasi/v.24-1.2802) | Pairwise integer costs, quantities, trip and stop IDs |
| P005 | [Vina Artania, Aghny Citra Harum and Puspa Nur Afifah](https://ejurnal.undana.ac.id/index.php/fraktal/article/view/28759) | Numerical conflict and time constraints, anonymous identifiers |
| P006 | [Diky Dwi Suprayitno and Widya Setiafindari](https://doi.org/10.59024/jisi.v4i4.2169) | Pairwise integer costs, load and stop IDs |
| P007 | [Xiongtao Fan, Lu Yang and Xuefeng Zhao](https://doi.org/10.1038/s41598-026-43977-9) | Stock sizes, demands and reported purchase totals |
| P008 | [Yasmine El Belghiti, Abdelfattah Mouloud and Aziz Soulhi](https://doi.org/10.3390/sci8110341) | Precedence, durations and equipment compatibility sets |
| P009 | [Pengfei Wang et al.](https://doi.org/10.3390/electronics15143122) | Grid cell indices and model parameters |
| P010 | [Qi Zhang et al.](https://doi.org/10.1038/s44335-026-00056-6) | Occupied lattice coordinates read from Figure 3A |
| P021 | [Tito Bisma May Willis and Ade Aisyah Arifna Putri](https://journal.itk.ac.id/index.php/sjt/article/view/8481356) | Volumes and the within-radius relation. The [diagram](assets/coverage.svg) visualizes our own two-plan comparison. |

For P005 and P021 we link to the journal pages. The frozen lists preserve the identifiers printed by the journals. Source corrections and earlier comparable results are welcome via the [contribution guide](CONTRIBUTING.md).

## Knowledge diffusion · 知识传播效率

The [astronomy ledger](diffusion/data/astronomy.csv) links to the method anchors and versioned arXiv applications. [Search requests](diffusion/data/astronomy/requests.json) identify the source of the recorded metadata. The public projection retains IDs, dates, categories, field-match indicators and limited title information. The [later LOF check](https://arxiv.org/pdf/0902.4764v1#page=4) is separate from the frozen comparison.

[Quantum measurement events](diffusion/data/events.csv) cite the relevant preprints, commits, releases and source locations. Metadata and hashes describe the [Qiskit Aqua releases](https://github.com/qiskit-community/qiskit-aqua/releases), PyPI distributions and other software named in the ledger. The original package code and archives are excluded. The [forest mapping ledger](diffusion/data/forestry.csv) credits Cohen, the NASA Technical Reports Server records and the journal sources. Dates and calculations here are interpretations of those public records.

传播研究保留文献、发行记录和对应的原文位置。软件档案、原始摘要和报告全文由原提供方管理。复用时请分别引用事件来源和果园的判定与计算。

## Round 2 · 第二轮的输入与衍生结果

The LiH and wetland follow-ups reuse the original files credited above. The grouping and planning certificates are new calculations. The multi-copy construction discusses [Kuang and Wang’s covering work](https://arxiv.org/abs/2608.13252) and other sources in the [prior-work notes](rounds/02/notes/02.zh-CN.md). For the BeH₂ calculation, coefficients and term labels were transcribed from [Kandala et al., Table S2](https://arxiv.org/pdf/1704.05018v1#page=21). Proofs, settings and numerical checks refer to the stated models.

| Study | Source and use |
| --- | --- |
| [Delivery and scheduling](rounds/02/tables/screening.csv) | Registry identifiers and bibliographic metadata from Crossref and the linked publications. The [case notes](rounds/02/notes/07b.zh-CN.md) specify table locations and interpretations. Inputs include [N044](https://doi.org/10.59024/jis.v3i1.1048), [N069](https://doi.org/10.53026/prosidingsntem.v4i1.82), [V017](https://doi.org/10.36456/buanamatematika.v13i1.7445), [N097](https://doi.org/10.33884/jrsi.v9i2.8801) and [V037](https://doi.org/10.47650/jsce.v4i1.718). |
| [Environmental siting](rounds/02/tables/environment.csv), [mapping](rounds/02/tables/maps.csv) and [holdout](rounds/02/tables/holdout.csv) | [Europe PMC](https://europepmc.org/) and the publishers identified by DOI or PMCID in each ledger. Numeric inputs, transcriptions and inferred bounds are distinguished in the corresponding notes. The reference-count example uses [Tables 3 and 8](https://doi.org/10.3389/frai.2022.964279). |
| [Star groups](rounds/02/tables/sky-groups.csv) | ESA’s Hipparcos catalogue as served by [NASA HEASARC](https://heasarc.gsfc.nasa.gov/w3browse/all/hipparcos.html), [Caballero and Dinis (2008)](https://arxiv.org/abs/0807.0895v1) and their [VizieR catalogue](https://doi.org/10.26093/cds/vizier.113290801), and [Hunt and Reffert (2024)](https://doi.org/10.26093/cds/vizier.36860042) via CDS VizieR. We include model assignments by HIP identifier, derived comparisons and group counts. The [catalogue replay](rounds/02/verification.md) uses separate external inputs. |

第二轮与首轮分开。原始论文、数据、题名、程序名与文献元数据的权利归原来源。数值推导、判定记录、可视化和程序依照本页开头的分类复用。研究所用地块表格、泡利项、印刷计数和星表各有适用条件，引用时请保留数据版本和分析口径。
