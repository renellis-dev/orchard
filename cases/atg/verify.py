# SPDX-License-Identifier: MIT
"""Exact checks for four-party extraction. Python 3.10+, standard library only.
Run python -I -S verify.py --self-test. No files are opened and no network is used.
The proofs in the accompanying note explain the reduction to finite tests.
"""
from fractions import Fraction as F
from itertools import combinations, product
from functools import lru_cache
from math import gcd, prod
import argparse


def check(ok, why):
    if not ok:
        raise ArithmeticError(why)


def parts(n, k):
    """All k unordered nonempty disjoint subsets of range(n), allowing deletions."""
    def visit(x, sets):
        if len(sets) > k or len(sets) + n-x < k:
            return
        if x == n:
            yield sets
            return
        yield from visit(x+1, sets)  # unused
        for i, block in enumerate(sets):
            yield from visit(x+1, sets[:i]+(block+(x,),)+sets[i+1:])
        if len(sets) < k:
            yield from visit(x+1, sets+((x,),))
    return visit(0, ())


def h(x, y):
    return (-1)**((x & y).bit_count())


def witness(sign_flip=False):
    # Labels refer to the complemented three-bit words as integers.
    a = [0, 2, 3, 2, 3, 1, 3, 2]
    b = [0, 2, 2, 2, 3, 3, 3, 1]
    p = [1, -1, -1, 1, 1, 1, 1, 1]
    q = [1, -1, 1, 1, -1, 1, 1, 1]
    if sign_flip:
        p[2] *= -1
    # Build all four maps and contract the original C_{-1}^tensor3.
    def mat(index, coeff):
        return [[coeff[7-x]*int(i == index[7-x]) for x in range(8)] for i in range(4)]
    A, Ap, B, Bp = mat(a, [1]*8), mat(a, p), mat(b, [1]*8), mat(b, q)
    C = [[prod(-1 if ((x >> t) & 1) == ((y >> t) & 1) == 0 else 1 for t in range(3))
          for y in range(8)] for x in range(8)]
    for i, j, u, v in product(range(4), repeat=4):
        val = sum(C[x][y]*A[i][x]*Ap[j][x]*B[u][y]*Bp[v][y]
                  for x in range(8) for y in range(8))
        check(val == int(i == j and u == v), 'wrong 4 by 4 witness')
    return 4**4


def rref(rows, width):
    # Integer row operations over Q. Input rows are coefficients followed by rhs.
    rows = [list(row) for row in rows]
    i = 0
    piv = []
    for j in range(width):
        k = next((k for k in range(i, len(rows)) if rows[k][j]), None)
        if k is None:
            continue
        rows[i], rows[k] = rows[k], rows[i]
        piv.append(j)
        for k, row in enumerate(rows):
            if k != i and row[j]:
                s = [rows[i][j]*x - row[j]*y for x, y in zip(row, rows[i])]
                d = gcd(*s) or 1
                rows[k] = [x//d for x in s]
        i += 1
    return rows, piv


@lru_cache(maxsize=None)
def planes(mask):
    """Return equations a.x = b defining the affine span of some cube vertices."""
    pts = [((i & 1)*2-1, ((i >> 1) & 1)*2-1, ((i >> 2) & 1)*2-1)
           for i in range(8) if (mask >> i) & 1]
    check(pts, 'empty set')
    # Perpendicular vectors to differences using integer elimination.
    rows, piv = rref([[p[j]-pts[0][j] for j in range(3)]+[0] for p in pts[1:]], 3)
    equations = []
    for f in set(range(3))-set(piv):
        a = [0]*3
        a[f] = prod(rows[i][j] for i, j in enumerate(piv))
        for i, j in enumerate(piv):
            a[j] = -rows[i][f]*a[f]//rows[i][j]
        equations.append(tuple(a)+(sum(x*y for x, y in zip(a, pts[0])),))
    check(all(sum(e[i]*p[i] for i in range(3)) == e[3] for e in equations for p in pts),
          'wrong affine equation')
    return tuple(equations)


@lru_cache(maxsize=None)
def possible(masks):
    # A rational affine space meets (Q^*)^3 iff nonempty and contained in
    # none of the three coordinate hyperplanes (Q is infinite).
    eqs = [e for m in masks for e in planes(m)]
    rows, piv = rref(eqs, 3)
    if any(not any(r[:3]) and r[3] for r in rows):
        return False
    return not any(not r[3] and sum(v != 0 for v in r[:3]) == 1 for r in rows)


def exclude36():
    # Four singleton columns are enough. Test all choices, without quotienting
    # by the affine group. Translate the first selected column to frequency zero.
    gs = list(parts(8, 3))
    check(len(gs) == 7770, 'incomplete triple enumeration')
    count = 0
    for y0, *ys in combinations(range(8), 4):
        codes = [1 << sum((h(x, y ^ y0) == 1) << j for j, y in enumerate(ys))
                 for x in range(8)]
        # OR, not sum: some four-column choices yield repeated cube vertices.
        def mask(g):
            v = 0
            for x in g:
                v |= codes[x]
            return v
        masks = {g: mask(g) for G in gs for g in G}
        for G in gs:
            check(not possible(tuple(sorted(masks[g] for g in G))), '3 by 6 not ruled out')
            count += 1
    check(count == 543900, 'wrong case count')
    return count


def exclude45():
    # After normalization choose the first two singleton columns 0,w.
    # In the extremal signed means (+1,-1) any block with a point outside
    # the chosen half needs at least TWO outside points with nonzero weights.
    # In a mixed block the two aggregate weights are fixed but not assumed positive.
    gs = list(parts(8, 4))
    check(len(gs) == 6951, 'incomplete quadruple enumeration')
    same = mixed = 0
    for w in range(1, 8):
        for G in gs:
            plus = [tuple(x for x in g if h(x, w) == 1) for g in G]
            minus = [tuple(x for x in g if h(x, w) == -1) for g in G]
            for inside, outside in [(plus, minus), (minus, plus)]:
                if all(inside) and all(len(g) != 1 for g in outside):
                    singles = [g[0] for g in G if len(g) == 1]
                    check(len(singles) >= 2, 'too few singleton rows')
                    a, b = singles[:2]
                    # The ratio is fixed by column zero. Every column group
                    # must have at least one column in the following half.
                    check(sum(h(a, y) == h(b, y) for y in range(8)) < 5, 'half too big')
                    same += 1
            if all(plus) and all(minus):
                for half in (plus, minus):
                    check(all(len(g) == 1 for g in half), 'wrong size of mixed block')
                    for y in set(range(8)) - {0, w}:
                        check(sum(h(g[0], y) for g in half) == 0, 'character did not vanish')
                mixed += 1
    check(mixed == 7*24 and same > 0, 'missing feasible sign patterns')
    return 7*len(gs), same, mixed


def mono(k, broken=False):
    # pi,rho are inverse permutations: output i,j reads input pi[i],rho[j].
    id4 = (0, 1, 2, 3)
    if k == -1:
        data = [
            (id4, id4, [1, F(1, 2), 1, 1], [1, -1, 2, 1]),
            ((0, 3, 1, 2), id4, [-1, F(-1, 2), 1, -1], [1, -1, 2, -1]),
            ((0, 2, 3, 1), id4, [1, 1, -1, 1], [1, 1, 1, -1])]
    else:
        k = F(k)
        d = k*k-2*k-1
        t = -(k+1)/(k-1)
        data = [
            (id4, (2, 1, 0, 3), [(k*k-1)/d, (1-k)/(k+1), 0, 0], [1, 1, t, t]),
            ((0, 2, 1, 3), (3, 1, 0, 2), [-2*k/d, 1/(k+1), (1-k)/(k*k+k), 0], [1, 1, -k, -k]),
            ((0, 2, 3, 1), (3, 2, 0, 1), [0, 1/(k+1), 2/(k*k+k), 1/k], [1, k, k, 1])]
    if broken:
        data[1] = (id4, *data[1][1:])
    for pi, rho, u, v in data:
        check(sorted(pi) == sorted(rho) == list(id4), 'permutation')
    for x, y in product(id4, repeat=2):
        value = sum(u[x]*v[y]*k**((pi[x] & rho[y]).bit_count()) for pi, rho, u, v in data)
        check(value == 1, 'wrong relabelling')
    return data


def two_inputs():
    """Check the signed case at 2, 4, and the finite steps of the obstruction at 8."""
    from itertools import permutations
    I = range(4)
    inv = (0, 1, 3, 2)
    for x, y in product(I, repeat=2):
        check(h(x, y) % 2 == 1, 'modulo two')
        val = F((5, 7, 10, 14)[x]*(1, -2, -1, 2)[y]*h(inv[x], y)
                + (3, 1, -2, -6)[x]*(1, 6, 15, 10)[y]*h(x, y), 8)
        check(val.denominator == 1 and val % 4 == 1, 'modulo four')
    # All relabellings of two bits are affine. After entrywise multiplication
    # by H, the ratio of phases is singular or gives a 3-cycle on nonzero labels.
    cycles = set()
    for p, r in product(permutations(I), repeat=2):
        D = []
        for x in I:
            signs = [h(p[x] ^ p[0], r[y] ^ r[0])*h(x, y) for y in I]
            D.append(next(z for z in I if [h(z, y) for y in I] == signs))
        if len(set(D)) == 4:
            check(all(D[x] != x for x in (1, 2, 3)), 'fixed point')
            cycles.add(tuple(D.index(y) for y in I))
        else:
            check(len(set(D)) <= 2, 'singular case')
    check(cycles == {(0, 2, 3, 1), (0, 3, 1, 2)}, 'permutation types')
    tested = 0
    for P in cycles:
        good = []
        for b, d, pairs in product(range(1, 16), range(1, 16), product((1, 2, 3), repeat=4)):
            tested += 1
            if all((pairs[i] & 1)*((b >> (i ^ j)) & 1) == (pairs[i] >> 1)*((d >> j) & 1)
                   for i, j in product(I, repeat=2) if j != P[i]):
                good.append((b, d, pairs))
        check(good == [(15, 15, (3, 3, 3, 3))], 'unexpected parity pattern')
    # Small moduli illustrate the unit argument. The proof handles all exponents.
    for mod in (2, 4, 8, 16, 32):
        for b0, b1, b2, b3 in product(range(1, mod, 2), repeat=4):
            g0 = b1*b3*pow(b2, -1, mod) % mod
            if all((w*w-b0*g0) % mod == 0 for w in [b1, b2, b3]):
                check(b0 == g0, 'unit identity')
    return tested


def interp(nodes, t):
    """Low-to-high coefficients of the t-th Lagrange cardinal polynomial."""
    p = [F(1)]
    for u in nodes:
        if u != t:
            p = [(a-u*b)/(t-u) for a, b in zip([F(0)]+p, p+[F(0)])]
    return p


def block(q, broken=False):
    # Check the actual Laurent map coefficients before extracting the constant.
    nodes = list(range(1, 2*q))
    L = {t: interp(nodes, t) for t in nodes}
    if broken:
        L[1][0] += 1
    count = 0
    for x, v, w, g in product(range(q), repeat=4):
        coeff = sum(t**v * L[t][x+w] * t**g for t in nodes)
        exp = 2*x*v - x*x - 2*x*w + g*g
        check(coeff == int(v+g == x+w), 'wrong interpolation sum')
        if coeff:
            check(0 <= exp == (g-x)**2 <= (q-1)**2, 'wrong Laurent exponent')
        check((coeff if exp == 0 else 0) == int(g == x and v == w), 'wrong constant term')
        count += 1
    return count


def require_rejection(fn, tag):
    try:
        fn()
    except ArithmeticError as error:
        check(tag in str(error), 'wrong reason')
        return
    raise ArithmeticError('corrupted witness accepted')


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--self-test', action='store_true')
    opt = parser.parse_args()
    print('Exact 4 x 4 witness. Output entries checked =', witness())
    check(all(sum(h(i, j)*h(k, j) for j in range(8)) == 8*(i == k)
              for i, k in product(range(8), repeat=2)), 'Walsh invertibility')
    print('4 x 5 excluded. Row families x frequencies, extremal and mixed candidates =', exclude45())
    print('3 x 6 excluded. Row families x singleton subsets =', exclude36())
    cand = [(a, b) for a in range(1, 9) for b in range(a, 10-a) if a*b > 16]
    check(cand == [(3, 6), (4, 5)], 'other possible shape')
    print('Maximum product at n = 3, kappa = -1, J = 1 is 16.')
    params = [F(i) for i in range(-30, 31) if i not in (0, 1)] + [F(-3, 7), F(1, 2)]
    for k in params:
        mono(k)
    print('Three-term relabelling. Rational parameters checked =', len(params))
    print('Two-input modular tests. Parity cases checked =', two_inputs())
    print('Laurent block. Index tuples checked =', sum(block(q) for q in range(1, 10)))
    if opt.self_test:
        require_rejection(lambda: witness(True), 'witness')
        require_rejection(lambda: mono(-1, True), 'relabelling')
        require_rejection(lambda: block(3, True), 'interpolation')
        check(possible((1, 255, 255)) and not possible((1, 2, 255)), 'affine sanity')
        print('Self-test passed. Three corruptions rejected and affine sanity tests passed.')
    print('PASS. Finite checks complete. See the proofs for the general statements.')


if __name__ == '__main__':
    main()
