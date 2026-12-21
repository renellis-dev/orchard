# Why sixteen groups cannot work

[中文手算证明](proof.zh-CN.md) · [Case and data](README.md) · [Computer-assisted proof](proof.md)

**Claim.** The [fixed LiH list](lih_jw.json) needs at least 17 fully commuting groups. The combinatorial obstruction below can be checked by hand. It reduces the last step to counting triangles in graphs on eight vertices.

Two checks tie the argument to this particular instance. Verify that the 424 words specified below occur in the input, and that the [17-group witness](group17.txt) partitions all 630 words into commuting sets. Both are mechanical. [One checker](crosscheck.py) constructs the 424 words directly from generators. [Another](verify.py) starts with the Pauli strings.

## 1. Extract 424 words

On 12 wires use the 24 Jordan–Wigner generators. Number wires from zero. Generator 2i has X at wire i and Z on all earlier wires. Generator 2i+1 uses Y in place of X. They square to the identity and distinct generators anticommute. Up to phase, represent a product by its set of generator indices.

Two products of four distinct generators commute precisely when their sets intersect in an even number of indices. Interchanging the products gives 16 minus the size of the intersection sign changes.

Write each index as 4u+s. Label s = 0, 1, 2, 3 by A, B, C, D. At each letter take u from the four ordinary values {0, 1, 2, 5}, reserving 3 as a special value.

| Words | Construction | Count |
| --- | --- | ---: |
| Core | One ordinary value at each letter | 4⁴ = 256 |
| Single-cell tests | Pick two letters and give each an ordinary value. Use the special value on both remaining letters. | 6 × 16 = 96 |
| Pair tests | Use only AB or only CD. At each of the two letters choose an unordered pair of different ordinary values. | 2 × 6² = 72 |

A grouping of the full list restricts to a grouping of these words. Discarding 206 other words can only help. We may assume a partition because duplicate memberships can be removed.

## 2. A group holds at most sixteen core words

Identify the four ordinary values with the four vectors of the binary plane. A core word is a vector in eight binary dimensions with four two-dimensional coordinates. Two core words commute when they differ in an even number of coordinates.

On one coordinate let q(x,y) = x + y + xy over the binary field. It vanishes only at zero. Let Q be the sum of q over all four coordinates. The condition on two words v and w is Q(v+w) = 0.

Translate a nonempty commuting family to contain zero. Now Q vanishes on the family, as does the polar form on each pair.

    B(v,w) = Q(v+w) + Q(v) + Q(w)

The one-coordinate form xy′ + x′y is nondegenerate, so B is nondegenerate. By bilinearity the span L lies in its orthogonal complement. Hence its dimension is at most four. Applying the polar identity repeatedly shows Q vanishes on all of L. The family has at most 2⁴ = 16 words.

**If sixteen groups suffice, every group is full.** Each contains exactly sixteen core words, forming a complete affine coset of a four-dimensional L with L = L⊥.

## 3. Four possible projection patterns

Each coordinate projection of L has full rank. Otherwise a nonzero vector supported there could be chosen orthogonal to L. It would belong to L and have Q = 1, a contradiction.

Among the fifteen nonzero vectors of L, each coordinate vanishes three times. That gives twelve zeros in all. A nonzero vector has either two or four nonzero coordinates, so exactly six vectors have support size two.

For coordinates i and j write tᵢⱼ for the dimension of the subspace of L supported there. Projection of that subspace onto i is injective, so tᵢⱼ ≤ 2. Inside the ij plane pair the orthogonal complement of the projection of L is exactly this supported subspace, since L = L⊥. Thus the projection has dimension 4 − tᵢⱼ. Its kernel is the subspace supported on the complementary pair kl. Consequently tᵢⱼ = tₖₗ.

There are $2^{t_{ij}} - 1$ nonzero vectors supported on each pair ij. Summing over the six pairs gives six. Complementary pairs have equal terms and each term is 0, 1 or 3. There are just two possibilities.

- **One complementary pair of pairs has dimension two.** The remaining dimensions are zero. On each dimension-two pair the projection is the graph of a permutation of the four values. Its four cells occur four times each. Call this P. The other four projections contain each cell once, called U. The two P supports have only 4 × 4 combinations, so the group contains their entire Cartesian product.
- **All six dimensions are one.** Each projection is an affine hyperplane in four binary dimensions. Both coordinate functionals in its equation are nonzero because the individual projections are onto. Splitting rows and columns into halves gives two opposite 2 × 2 blocks, each cell occurring twice. Call this H.

In the order AB, CD, AC, BD, AD, BC, the patterns are **PPUUUU, UUPPUU, UUUUPP, HHHHHH**. Write their counts as k, l, m and t respectively.

## 4. What the extra words force

For a single-cell test to join a group, every core word must match both its specified row and its specified column, or neither. Only P can do this, and the cell must be on its permutation. Each direction needs all sixteen cells, so k, l and m are each at least four.

For a pair test, membership of the chosen row pair must agree with membership of the chosen column pair. A P projection allows exactly six tests, the images of its six row pairs. H allows just its two blocks. U allows none. The 36 tests on AB therefore force 6k + 2t ≥ 36. Ignoring conflicts among the tests themselves only relaxes the problem.

Fix an AB cell. If it occurs in x of the P projections and h of the H projections, count its sixteen core words.

    4x + 2h + (16 − k − t) = 16,     x ≥ 1.

The same equation holds for CD. The other directions imply k+t, l+t and m+t are all even.

- If k = 4, then t ≤ 4 and at most 32 pair tests can fit.
- If k is odd, then l and m are at least five and t is odd. Only k = 5 and t = 1 fit, again accommodating at most 32 tests.
- This leaves (k,t) = (6,0), (6,2) or (8,0). The first would require 4x = 6.

## 5. Two overlap graphs

Keep just the k groups of type PPUUUU. Draw two graphs on the same k vertices, one for AB and one for CD. Two vertices are adjacent if their permutations share a cell.

**The graphs must be edge-disjoint.** Sharing a cell on both sides would give a common core word by the Cartesian product property. Equivalently, the AB graph must fit inside the complement of the CD graph.

The number of shared cells of two permutations is the number of fixed points of their relative permutation. A shared image of an unordered row pair means the relative permutation preserves that pair as a set.

| Relative permutation | Parity | Shared cells | Preserved pairs |
| --- | --- | ---: | ---: |
| Identity | Even | 4 | 6 |
| Transposition | Odd | 2 | 2 |
| Two disjoint transpositions | Even | 0 | 2 |
| 3-cycle | Even | 1 | 0 |
| 4-cycle | Odd | 0 | 0 |

### Case I. Six P projections and two H projections

Here 4x + 2h = 8, so h is zero or two. The two H supports coincide. Relabel the row and column halves so that H occupies the two off-diagonal blocks. Each diagonal cell occurs in two P projections and each off-diagonal cell in one.

Take a whole row half as the input pair. The H projections supply only the opposite column half. The six permutations must cover the other five images. In all six images the columns on the same side as the row half occur eight times, counting endpoints. The five required images use six such endpoints. The remaining image must be that same-side column half once more.

Thus two permutations preserve the halves, and four give the four mixed images. For a mixed input pair H contributes nothing, so the six images are distinct. The two half-preserving permutations are therefore the only pair sharing any pair images.

Every other relative permutation is a 3-cycle or 4-cycle. For those pairs, equal parity gives one shared cell and opposite parity gives none. The number S of same-parity pairs among six permutations can be 6, 7, 10 or 15. There are eight shared cells counted with multiplicity. Correcting for the exceptional pair in the table gives

    8 = S + 3,     8 = S − 1,     or     8 = S + 2.

Only the last works, with S = 6 and a transposition. Each graph consists of two triangles joined by a single edge. Its complement is bipartite. A triangle cannot fit inside it.

### Case II. Eight P projections and no H projections

Every cell occurs twice. For any fixed row pair, the eight images are eight edges on four columns, with multiplicities. They cover all six column pairs. Every vertex has degree four. Removing one complete graph leaves a perfect matching. Exactly two images are repeated once for each row pair.

Let d, a, b and c count unordered pairs of permutations whose relative permutation is respectively the identity, a transposition, two disjoint transpositions or a 3-cycle. Count repeated pair images, repeated cells and same-parity pairs.

    6d + 2a + 2b = 12
    4d + 2a + c = 16
    S = d + b + c = 22 − 6d − 3a

The possible values of S for eight permutations are 28, 21, 16, 13 and 12. Only 16 and 13 are at most 22 and congruent to 1 modulo 3. The parity classes therefore split as 6 + 2 or 5 + 3.

Fix a permutation p whose parity class has size E. Use subscripts for counts involving p. Each of its four cells has exactly one partner. Each pair image has at most one partner. Thus

    4dₚ + 2aₚ + cₚ = 4
    dₚ + bₚ + cₚ = E − 1
    3dₚ + aₚ + bₚ ≤ 3.

It follows that bₚ = E − 5 + 2aₚ + 3dₚ. A duplicate has dₚ = 1 and forces aₚ = bₚ = cₚ = 0 and E = 2.

**Split 6 + 2.** Here a + 2d = 2. Without a duplicate in the small class, each of its vertices needs aₚ ≥ 2. Each transposition crosses classes and counts once on the small side, forcing a ≥ 4. So the two small vertices are duplicates and a = 0. Each large-class vertex has exactly one double-transposition partner. The graph is a complete graph on six vertices minus a perfect matching, plus an isolated edge.

**Split 5 + 3.** There are no duplicates and a = 3. Each small-class vertex has aₚ ≥ 1 and each large-class vertex has aₚ ≤ 1. The transpositions form a matching from the smaller class into three of the larger vertices. The smaller class forms a triangle. The three matched large vertices each have two double-transposition partners and the other two have none. This gives a complete graph on five vertices missing just the triangle on the matched three.

Let T count triangles and M be the maximum number of triangles containing one edge. If one graph embeds into another, neither statistic can exceed the corresponding host statistic.

![The two possible overlap graphs and their complements, with matching vertex labels within each pair.](../../assets/overlap.svg)

| Split | Overlap graph (T, M) | Complement (T, M) |
| --- | --- | --- |
| 6 + 2 | (8, 2) | (6, 2) |
| 5 + 3 | (4, 3) | (4, 2) |

In each pair of diagrams the same number identifies the same vertex. Only numbered points are vertices. The orange edge 4–5 in the third diagram lies in three triangles, one each through 1, 2 and 3.

For 6 + 2, the large component is complete tripartite with two vertices in each part, giving 2³ triangles. In its complement, each of three matching edges makes a triangle with either small vertex. For 5 + 3, the edge between the two unmatched large vertices belongs to three triangles. In its complement one large triangle remains. Each of its edges forms one further triangle with a small vertex.

An AB graph of type 6 + 2 has too many triangles for either complement. An AB graph of type 5 + 3 has too many triangles through one edge for either complement. Neither choice works.

This rules out sixteen groups. The [explicit partition](group17.txt) proves the minimum is **seventeen** for this input and notion of commutation.

For an optional check of just the last step, run `python cases/lih/triangles.py` from the repository root. The [script](triangles.py) starts from the two graph descriptions, counts triangles and tries all 4 × 8! alignments.
