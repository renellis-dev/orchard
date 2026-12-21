# An exact 17-setting certificate for a fixed LiH Pauli list

[Proof by hand](hand-proof.md) · [中文手算证明](proof.zh-CN.md) · [Case and data](README.md)

**Claim.** The anticommutation graph of the 630 nonidentity words in the bundled [input](lih_jw.json) has chromatic number 17. The vertex set and order are fixed by the original data file in [the October 2026 deposit](https://doi.org/10.5281/zenodo.23202274). The reference construction and numerical lower bound appear in [Table 6 of Zahariev and Glezakou, v2](https://arxiv.org/pdf/2607.16869v2#page=18). The proof below is a finite, computer-assisted proof for this particular list.

## 1. Interpretation and upper bound

At a site, two different nonidentity Pauli letters anticommute. Hence two words anticommute exactly when the number of such sites is odd. A color class consists of pairwise commuting words. An overlapping cover can be made disjoint by assigning each word to one of its covering sets. The identity can be added to any setting. These operations cannot increase the minimum number of settings.

The checker constructs this graph directly from the letters and finds 76,272 edges. It verifies two partitions into 17 nonempty groups, including [group17.txt](group17.txt). It also checks explicit Clifford conjugations to signed Z words in [settings.json](settings.json). For the lower bound it suffices that every set jointly diagonalizable by a fixed unitary commutes. No information about a quantum state or variance enters the proof.

## 2. A witness on 424 vertices

The labels A, B, C and D are four coordinates. To locate particular words, write xᵢ for membership of the ith letter in {X,Y}, and zᵢ for membership in {Y,Z}. Indices start at zero. Compute yᵢ = zᵢ + ∑_{j>i} xⱼ modulo 2, where the sum is over j greater than i. At position i, retain generator 2i when xᵢ + yᵢ is odd and generator 2i + 1 when yᵢ is one. The generator number 4u + s carries orbital u and coordinate s with A=0 through D=3. This lookup is just a way to find the witness. The checker tests all conflicts from the original words.

Take the four orbital values (0,1,2,5), relabeled (0,1,2,3) on each coordinate. Reserve orbital 3 as a separate extra value before relabeling. All 424 requested labels are distinct and present in the input.

1. **Core.** Take all 4⁴ words with one ordinary value at each of A, B, C and D. This gives 256 vertices.
2. **Single-cell tests.** Choose any two coordinates, take one ordinary value on each, and put the extra value on the other two. This gives 6 × 16 = 96 vertices.
3. **Pair tests.** Choose either AB or CD. In each chosen coordinate take an unordered pair of distinct ordinary values. There is no label on either other coordinate. This gives 2 × 6² = 72 vertices.

Discarding all other vertices weakens the desired lower bound. In particular we will sometimes ignore conflicts between tests, which can only enlarge the set of possible colorings.

## 3. What a 16-color partition must look like

Fix A in the core. Each of the four 64-vertex slices has no independent set of size 5 and has exactly 720 independent sets of size 4. In the checker, the recursion in **full** tries every increasing choice of vertices, retaining precisely the untried vertices compatible with all previous choices. It discards a branch only if fewer than four vertices could be reached. At every fourth vertex it requires the remaining mask to be empty. A fifth vertex in any independent set of five would have survived at the node defined by its first four vertices.

Thus a group has at most 16 core vertices. A 16-coloring of 256 core vertices has to use exactly 16 in every group and four in each slice. Join the four lists of 720 candidates under cross-slice compatibility. Exhaustive intersection of these lists gives exactly 4,320 full groups.

Project a full group onto the 4 × 4 array of values for any chosen coordinate pair. Classify each projected array and check the possible tests that could coexist with that group. The tests are evaluated using the original Pauli graph. In particular no assertion about the projection automatically implies a test is allowed.

|Type|Cell multiplicities|Possible single tests|Possible pair tests for AB or CD|
|---|---|---|---|
|P|Four cells of a permutation, each repeated 4 times|Exactly those four|The six images of the two-element subsets under the permutation|
|H|Two complementary 2 × 2 blocks, each occupied cell repeated twice|None|The two matched pairs of row and column halves|
|U|Every cell once|None|None|

For the ordered list AB, CD, AC, BD, AD, BC, the only type sequences and their counts are PPUUUU (576), UUPPUU (576), UUUUPP (576) and HHHHHH (2,592). The checker exhausts all six projections for each of the 4,320 groups. In a PPUUUU group the two permutations specify a full Cartesian product of 4 × 4 choices. The projections allow only 16 distinct core words and the group needs them all.

## 4. Counting restrictions

Let k, l, m, t count the four types of group in the preceding order. Their sum is 16. The sixteen single tests on each coordinate pair force k, l, m ≥ 4. For a fixed AB cell, let x count its P occurrences and h count the H projections covering it. Counting its 16 core words gives

    4x + 2h + (16 − k − t) = 16,   x ≥ 1.

The same equation holds for CD. The corresponding equations for the other pairs imply k+t, l+t and m+t are all even. The 36 AB pair tests also require 6k+2t ≥ 36. Enumerating these four small integers leaves just three possibilities for (k,t), namely (6,0), (6,2) and (8,0). The first already fails the cell equation.

## 5. The final obstruction

Choose one PPUUUU group and put it first. Relabel values independently on B and on D to make both its permutations the identity. All necessary conditions used below are invariant under these relabelings. We require neither a symmetry of the full physical input nor a relabeling of the other 206 words.

Check AB and CD separately. For each of the remaining (k,t) cases, enumerate multisets of t half projections from the 18 possible H supports. This fixes the number h for each cell. The cell equation fixes x. If any x is nonintegral or below one, discard this choice. Subtract the identity once. Enumerate every multiset of the remaining k−1 permutations that exhausts the prescribed cell counts, allowing repeats. Reject a branch if even six pair tests per remaining permutation could not cover the outstanding tests. This leaves the following necessary possibilities. Allowing the halves on AB and CD to vary independently relaxes the problem.

|k|t|Distinct normalized multisets|AB clash masks|CD clash masks over all pairings|
|---:|---:|---:|---:|---:|
|6|0|0|0|0|
|6|2|36|30|90|
|8|0|39|39|3,780|

Define a clash between indices i and j in one projection if their two permutations use a common cell. On AB, order the non-anchored permutations canonically. On CD, try **every** ordering of the non-anchored permutations. Keeping the first identity fixed loses no choice because it represents the same distinguished group on both sides. The program stores the clashes as a bit mask over the unordered pairs of indices. Deduplication only merges identical masks.

Every possible AB mask has a nonempty intersection with **every** possible CD mask in the same row of the table. Thus some two PPUUUU groups share an AB cell and a CD cell simultaneously. Each group contains their entire Cartesian product, so the two groups contain the same core word. This contradicts a partition. No 16-coloring exists, and the explicit upper bound proves equality at 17.

## 6. Verification scope

Run [verify.py](verify.py) from this directory with Python 3.10 or later. All counting and combinatorial checks use exact integers. The proof never reads a solver log or a table of generated independent sets. It does not certify energy estimation with the fewest shots, an optimal circuit depth, or a minimum for a different Hamiltonian support. [A second implementation](crosscheck.py) checks the lower bound using forward generator products and unanchored permutations.
