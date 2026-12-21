# SPDX-License-Identifier: MIT
"""Optional numerical reconstruction of the three local certificates.

This script compares candidates in memory. It never overwrites evidence.
The exact verification and Lean proof do not depend on these packages.
"""

import math
import os
from itertools import combinations, combinations_with_replacement, product

for name in ("OPENBLAS_NUM_THREADS", "MKL_NUM_THREADS", "OMP_NUM_THREADS"):
    os.environ[name] = "1"

import clarabel
import numpy as np
import scipy.linalg as la
import scipy.sparse as sparse
import sympy

from verify import EDGES, LABELS, PAIRS, SIZES, point, read, verify


basis = np.eye(29, dtype=np.int64)
one = basis[0]
X = {(i, j): basis[n] for n, (i, j) in enumerate(PAIRS, start=1)}
X.update({(j, i): a for (i, j), a in X.items()})
X.update({(i, i): one*0 for i in range(8)})
target = 96*one-sum(X[p] for p in EDGES)


def code(w):
    return "".join(map(str, w))


def mass(w):
    return 9*sum(w)**2*one - 4*sum(w[i]*w[j]*X[i, j] for i, j in PAIRS)


def mul(a, b):
    return np.outer(a, b)+np.outer(b, a)


def affine_pool(j, groups):
    yield "1", one
    yield "bads", -target
    a = np.array(point(LABELS[j]))
    for k, word in enumerate(LABELS):
        if k != j:
            yield "v"+str(k), 2*(a-np.array(point(word)))
    for p in PAIRS:
        yield "d"+code(p), X[p]
        yield "u"+code(p), 9*one-X[p]
    for a, b, c in combinations(range(8), 3):
        yield "e"+code((a, b, c)), 81*one-4*(X[a, b]+X[a, c]+X[b, c])
        for i, k, l in ((a, b, c), (a, c, b), (b, a, c)):
            yield "t"+code((i, k, l)), X[i, k]+X[k, l]-X[i, l]
    for a, b, c in product(*groups):
        w = tuple({a: 3, b: 2, c: 3}.get(i, 0) for i in range(8))
        yield "m"+code(w), mass(w)


def proposed(j, groups):
    for i, k, l, h in combinations(range(8), 4):
        for a, b, c, d in ((i, k, l, h), (i, l, k, h), (i, h, k, l)):
            yield ("p"+code((a, b, c, d)), mul(X[a, c], X[b, d])
                   + mul(X[a, d], X[b, c])-mul(X[a, b], X[c, d]))
    # Auxiliary directions for screening only. Discard all r,a,b rows before
    # rational reconstruction. None belongs to the certificate language.
    for (a, b), (c, d) in combinations(PAIRS, 2):
        u = 18*one-X[a, c]-X[b, c]-X[a, d]-X[b, d]
        yield "r", 4*mul(9*one-X[a, b], 9*one-X[c, d])-mul(u, u)
    for a, b, c in combinations(range(8), 3):
        for i, k, l in ((a, b, c), (a, c, b), (b, c, a)):
            x, y, z = X[i, l], X[k, l], X[i, k]
            yield "a", mul(81*one-4*(x+y+z), z)-mul(x-y, x-y)
            yield "b", mul(18*one, x+y)-mul(9*one, z)-mul(x+y, x+y)
    batches = [combinations_with_replacement(g, n) for g, n in zip(groups, [3, 2, 3])]
    all_mass = {tuple((a+b+c).count(i) for i in range(8)) for a, b, c in product(*batches)}
    for w in sorted(all_mass):
        yield "q"+code(w), mul(mass(w), one)
        for letter in "ABC":
            r = tuple(u if c == letter else 0 for c, u in zip(LABELS[j], w))
            s = tuple(u-v for u, v in zip(w, r))
            x, y = mass(r), mass(s)
            yield "s"+code(r+s), 2*mul(x+y, mass(w))-mul(x-y, x-y)


def pool(j):
    z = np.array(point(LABELS[j]))
    groups = [[i for i, c in enumerate(LABELS[j]) if c == k] for k in "ABC"]
    forms = list(affine_pool(j, groups))
    rows = [(s, a) for s, a in proposed(j, groups) if z@a@z == 0]
    for s, a in forms:
        if a@z == 0:
            rows.extend((s+"*"+t, mul(a, b)) for t, b in forms if t >= s or b@z)
    return z, np.array([s for s, _ in rows]), np.stack([a for _, a in rows])


def pivots(g):
    return la.qr(g, mode="economic", pivoting=True)[2][:np.linalg.matrix_rank(g)]


def settings():
    cfg = clarabel.DefaultSettings()
    cfg.verbose = False
    cfg.max_threads = 1
    cfg.tol_feas = cfg.tol_gap_abs = cfg.tol_gap_rel = 1e-8
    return cfg


def system(z, matrices, scale):
    grad = (matrices@z)[:, 1:]
    hess = matrices[:, 1:, 1:]*.5
    idx = np.sort(pivots(grad))
    a, b = np.tril_indices(28)
    p = np.column_stack((grad[:, idx]/scale, hess[:, a, b]*np.where(a == b, 1, 2**.5)))
    norms = np.maximum(np.linalg.norm(p, axis=1), 1e-8)
    p /= norms[:, None]
    trace = np.r_[np.zeros(len(idx)), (a == b).astype(float)]
    psd = -sparse.eye(len(a), len(trace), k=len(idx))
    return grad, hess, idx, sparse.csr_matrix(p), norms, trace, psd


def eligible(s):
    if "*" not in s:
        return s[0] in "pqs"
    a, b = s.split("*")
    return a == "bads" or (a[0] in "mt" and b[0] in "vte")


def select(z, tags, matrices):
    # Unit-trace moment matrices, then at most 500 violated directions per round.
    grad, hess, idx, p, norms, trace, psd = system(z, matrices, 3.)
    objective = np.r_[target[1:][idx]/3, np.zeros(psd.shape[0])]
    active = {k for k, t in enumerate(tags) if "*" not in t or t.endswith("*1")
              or t.startswith("m") or t.split("*")[1][0] == "v"}
    cfg = settings()
    for _ in range(18):
        ids = np.array(sorted(active))
        a = sparse.vstack((sparse.csr_matrix(trace), psd, -p[ids]), format="csc")
        b = np.r_[1., np.zeros(psd.shape[0]+len(ids))]
        cones = [clarabel.ZeroConeT(1), clarabel.PSDTriangleConeT(28),
                 clarabel.NonnegativeConeT(len(ids))]
        res = clarabel.DefaultSolver(sparse.csc_matrix((len(trace),)*2),
                                     objective, a, b, cones, cfg).solve()
        gap = p@np.asarray(res.x)
        w = np.zeros(len(tags))
        w[ids] = np.array(res.z[1+psd.shape[0]:])/norms[ids]
        eig = np.linalg.eigvalsh(-np.einsum("i,ijk->jk", w, hess))
        if eig[0] > 1e-8 and np.max(np.abs(target[1:]-grad.T@w)) < 1e-5:
            break
        more = {int(k) for k in np.argsort(gap)[:500] if gap[k] < -1e-6}-active
        if not more:
            break
        active.update(more)
    print(f"Screened {len(tags)} directions, initial support {sum(w>0)}.")
    return (w > 0) & np.array([eligible(s) for s in tags])


def exact(w, tags, matrices, z):
    # Round free coefficients. Solve a nonsingular minor for the others.
    g = (matrices@z)[:, 1:]
    cols = pivots(g)
    r = len(cols)
    rows = la.qr((g[:, cols]*w[:, None]).T, mode="economic", pivoting=True)[2][:r]
    u = np.rint(10**8*w).astype("int64")
    u[rows] = 0
    a = sympy.Matrix(g[rows][:, cols].T.tolist())
    b = sympy.Matrix((-(u.astype(object)@g[:, cols])).tolist())
    v = a.inv()*b
    common = math.lcm(*(int(t.q) for t in v))
    ints = [common*int(t) for t in u]
    for i, k in enumerate(rows):
        ints[k] = int(common*v[i])
    factor = math.gcd(*ints)
    ints = [t//factor for t in ints]
    if min(ints) < 0 or np.any(np.array(ints, dtype=object)@g):
        return None
    h = np.zeros((28, 28), dtype=object)
    for t, m in zip(ints, matrices):
        h -= m[1:, 1:].astype(object)*t
    if np.linalg.eigvalsh(h.astype(float))[0] <= 0:
        return None
    from verify import positive_definite
    positive_definite(h.tolist())
    return {str(n): t for n, t in zip(tags, ints) if t}


def shrink(z, tags, matrices):
    grad, hess, _, p, norms, trace, psd = system(z, matrices, 2.)
    cfg = settings()
    cfg.max_iter = 95
    ids = np.arange(len(tags))
    price = np.ones(len(tags))
    best = None
    for _ in range(14):
        a = sparse.vstack((psd, -p[ids]), format="csc")
        b = np.r_[np.zeros(psd.shape[0]), price[ids]]
        cones = [clarabel.PSDTriangleConeT(28), clarabel.NonnegativeConeT(len(ids))]
        res = clarabel.DefaultSolver(sparse.csc_matrix((len(trace),)*2),
                                     -trace, a, b, cones, cfg).solve()
        w = np.zeros(len(tags))
        w[ids] = np.array(res.z[psd.shape[0]:])/norms[ids]
        eig = np.linalg.eigvalsh(-np.einsum("i,ijk->jk", w, hess))
        if eig[0] <= 0 or np.max(np.abs(grad.T@w)) > .05:
            break
        strength = w*norms
        for eps in (.02, .005, .001, 1e-4, 1e-5, 1e-7):
            mask = strength > eps
            if not mask.any():
                continue
            answer = exact(w[mask]/w[mask].max(), tags[mask], matrices[mask], z)
            if answer:
                if best is None or len(answer) < len(best):
                    best = answer
                break
        price = (.05+strength)**(-.7)
        price /= np.median(price[strength > .02])
        ids = np.where(strength > max(1e-5, min(.1, .1*eps)))[0]
    return best


if __name__ == "__main__":
    for j in SIZES:
        z, tags, forms = pool(j)
        keep = select(z, tags, forms)
        candidate = shrink(z, tags[keep], forms[keep])
        if candidate != read(j):
            raise RuntimeError(f"Cell {j}: numerical run differs. Use verify.py to check the saved proof.")
        verify(j, candidate)
        print(f"Cell {j}: regenerated all {len(candidate)} weights exactly.")
