# SPDX-License-Identifier: MIT
"""End-to-end small exact contractions of the four separate maps.
No imports from verify.py, no spectral or tensor libraries. Python >= 3.10.
"""
from itertools import product
from collections import defaultdict
from fractions import Fraction as R
from math import prod


def unit(rows, k):
    return [int(j == k) for j in range(rows)]


def inverse(A):
    n = len(A)
    M = [list(map(R, row))+unit(n, i) for i, row in enumerate(A)]
    for i in range(n):
        p = next(j for j in range(i, n) if M[j][i])
        M[p], M[i] = M[i], M[p]
        M[i] = [x/M[i][i] for x in M[i]]
        for j in range(n):
            if i != j:
                M[j] = [x-M[j][i]*y for x, y in zip(M[j], M[i])]
    return [row[n:] for row in M]


def V(n):
    return inverse([[t**k for k in range(n)] for t in range(1, n+1)])


def prepare(C, d):
    q = len(C)
    # B' sends y to the column of powers at y+1.
    Bp = [[(y+1)**k for y in range(len(C[0]))] for k in range(d)]
    Bs = []
    for row in C:
        # Choose d support points; invert exactly over the rationals.
        J = [j for j, u in enumerate(row) if u][:d]
        if len(J) < d:
            raise ValueError('too few nonzeros')
        L = inverse([[row[j]*r[j] for r in Bp] for j in J])
        Bs.append([[line[J.index(j)] if j in J else 0 for j in range(len(row))] for line in L])
    return q, V(2*q-1), Bp, Bs


def transfer(table, C, incoming, z, corrupt=False):
    # State labels at a, a', b are separate. On the first round they are
    # supplied by D_(2q-1). Later each site combines its own old label with
    # a fresh bit. Do NOT assume agreement in this function.
    q, L, Bp, Bs = table
    result = defaultdict(R)
    for bit in range(2 if incoming is not None else 2*q-1):
        if incoming is None:
            ta, tw, tb = [bit+1]*3
        else:
            ta, tw, tb = [2*u+bit+1 for u in incoming]
            if corrupt:
                ta = bit+1
            if max(ta, tw, tb) > 2*q-1:
                continue
        for x, row in enumerate(C):
            for y, value in enumerate(row):
                if not value:
                    continue
                A = [(v, ta**v*z**(2*x*v)) for v in range(q)]
                Ap = [(w, L[x+w][tw-1]*z**(-x*x-2*x*w)) for w in range(q)]
                B = [(g, b, tb**g*z**(g*g)*r[y]) for g in range(q)
                     for b, r in enumerate(Bs[g]) if r[y]]
                Bprime = [(bp, r[y]) for bp, r in enumerate(Bp)]
                for (v, i), (w, j), (g, b, k), (bp, l) in product(A, Ap, B, Bprime):
                    result[(x, x, g), (v, w, b, bp)] += value*i*j*k*l
    return {key: value for key, value in result.items() if value}


def add(total, term, factor):
    for key, x in term.items():
        total[key] += x*factor


def tidy(data):
    return {k: v for k, v in data.items() if v}


def run(Cs, ds, corrupt=False, premature=False):
    tables = [prepare(C, d) for C, d in zip(Cs, ds)]
    qs = list(map(len, Cs))
    if sorted(qs, reverse=True) != qs:
        raise ValueError('row sizes must be nonincreasing')
    degrees = [(q-1)**2 for q in qs]
    def chain(common=None):
        state = {(None, ()): R(1)}
        for pos, (C, table, D) in enumerate(zip(Cs, tables, degrees)):
            # The sum is evaluated before reusing a label. For the negative
            # test we intentionally pass a single evaluation through the chain.
            nodes = [(common, 1)] if common else list(enumerate(V(D+1)[0], 1))
            nxt = defaultdict(R)
            for inc in {e[0] for e in state}:
                image = defaultdict(R)
                for j, weight in nodes:
                    add(image, transfer(table, C, inc, R(j), corrupt and pos == 1), weight)
                image = tidy(image)
                for (tag, letters), val in state.items():
                    if tag == inc:
                        for (out, indices), coef in image.items():
                            nxt[out, letters+(indices,)] += coef*val
            state = tidy(nxt)
        return {key: val for (tag, key), val in state.items() if tag == (0, 0, 0)}
    if premature:
        accum = defaultdict(R)
        for i, weight in enumerate(V(1+sum(degrees))[0], 1):
            add(accum, chain(i), weight)
        return accum[tuple([(0, 1, 0, 0)]+[(0, 0, 0, 0)]*(len(Cs)-1))]
    accum = chain()
    expected = {key: 1 for key in product(*[[(a, a, b, b) for a in range(q) for b in range(d)]
                                           for q, d in zip(qs, ds)])}
    if accum != expected:
        raise ArithmeticError('contraction mismatch')
    return prod(qs), prod(ds), (prod(qs)*prod(ds))**2


def batched(C, d, p):
    # Independent copies in one round. Retain the ENTIRE returned shared label.
    q = len(C)
    table = prepare(C, d)
    D = p*(q-1)**2
    result = defaultdict(R)
    for j, weight in enumerate(V(D+1)[0], 1):
        item = transfer(table, C, None, R(j))
        for terms in product(item.items(), repeat=p):
            keys, values = zip(*terms)
            result[keys] += weight*prod(values)
    expected = {key: 1 for key in product([((x, x, x), (v, v, b, b)) for x in range(q)
                                           for v in range(q) for b in range(d)], repeat=p)}
    if tidy(result) != expected:
        raise ArithmeticError('batch mismatch')
    print('Parallel batch p =', p, ' nonzero entries including returned labels =', len(expected))


def main():
    cz = [[-1, 1], [1, 1]]
    c = [[R(3, 5), -2], [R(-3, 7), 8]]
    sparse = [[1, 0, 1], [0, -2, 1], [3, 1, 0]]
    cases = [([cz]*2, [2]*2), ([cz, c, cz], [2]*3), ([cz]*3, [2]*3),
             ([sparse, c], [2, 2]), ([sparse, [[3, 0], [0, 2]]], [2, 1])]
    for Cs, ds in cases:
        a, b, size = run(Cs, ds)
        print('rounds =', len(Cs), ' target =', (a, b), ' entries =', size)
    batched(cz, 2, 2)
    batched(sparse, 2, 2)
    try:
        run(*cases[0], corrupt=True)
    except ArithmeticError as e:
        if 'contraction mismatch' not in str(e):
            raise
        print('Rejected an incorrect tag update at site a.')
    else:
        raise ArithmeticError('corrupt composition passed')
    bad = run(*cases[2], premature=True)
    if bad != R(-45, 2):
        raise ArithmeticError('expected nonzero counterexample to premature reuse')
    print('Rejected premature reuse. Spurious off-diagonal coefficient =', bad)
    print('PASS. Exact rational contractions including off-diagonal entries.')


if __name__ == '__main__':
    main()
