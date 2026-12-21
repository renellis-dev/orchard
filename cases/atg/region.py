# SPDX-License-Identifier: MIT
"""Exact interval certificate for the exponent. Plot samples are separate float tests.
Python 3.10+, standard library. Run: python -I -S region.py
"""
from fractions import Fraction as F
from itertools import product
from math import log2


def require(ok, name):
    if not ok:
        raise ArithmeticError(name)


def ln_bounds(x, count=40):
    """Enclose ln x for rational x >= 1 with a positive series and geometric tail."""
    x = F(x)
    require(x >= 1, 'log domain')
    z = (x - 1) / (x + 1)
    first = 2 * sum(z**(2*k+1) / (2*k+1) for k in range(count))
    tail = 2 * z**(2*count+1) / ((2*count+1)*(1-z*z))
    return first, first + tail


def certify():
    l2, u2 = ln_bounds(2)
    l3, u3 = ln_bounds(3)
    # t=1-ln 2/ln 3. Round outward before feeding rational endpoints to ln_bounds.
    a, b = F('0.36907024642854'), F('0.36907024642855')
    require(F(1, 4) < a < 1 - u2/l3 <= 1 - l2/u3 < b < F(1, 2), 't bracket')

    def H(t):
        lo, hi = ln_bounds(1/t)
        lo2, hi2 = ln_bounds(1/(1-t))
        return (t*lo+(1-t)*lo2)/u2, (t*hi+(1-t)*hi2)/l2

    # H increases up to 1/2, and gamma = 1-H(t).
    left, right = 1-H(b)[1], 1-H(a)[0]
    require(F('0.0500444728116') < left <= right < F('0.0500444728118'), 'gamma bracket')
    require(ln_bounds(F('1.03529683762'))[1] < left*l2 and
            right*u2 < ln_bounds(F('1.03529683763'))[0], 'exponential bracket')
    print('Certified by rational intervals: 0.36907024642854 < t* < 0.36907024642855')
    print('0.0500444728116 < gamma* < 0.0500444728118')
    print('1.03529683762 < 2^gamma* < 1.03529683763')


def entropy(weights):
    return -sum(p * log2(p) for p in weights if p)


def hb(t):
    return entropy([t, 1-t])


def plot_samples():
    # Numerically check attainable distributions for all plotted vertices.
    # Order: (row0,col0), (row0,col1), (row0,col2), (row1,col0).
    # Rows in the first interval can output less than the entropy they have.
    samples = []
    for i in range(61):
        samples.append((i/180, log2(3), [1/6, 1/3, 1/3, 1/6]))
    for i in range(81):
        b = 1/3 + i/480
        samples.append((b, hb(b)+1-b, [b/2, (1-b)/2, (1-b)/2, b/2]))
    for i in range(61):
        r = .5 + i*(hb(.25)-.5)/60
        samples.append((r, 2-r, [.25]*4))
    for i in range(91):
        t = .25 + i/360
        samples.append((hb(t), (1-t)*log2(3), [(1-t)/3]*3 + [t]))
    eps = 1e-12
    for x, y, p in samples:
        a, b, c, d = p
        require(abs(sum(p)-1)<eps and min(p) >= 0, 'probability')
        slack = [hb(d)-x, entropy([a+d, b, c])-y, entropy(p)-x-y]
        require(-eps < min(slack) < eps, 'frontier')
    for (x, y, _), (xx, yy, _) in zip(samples, samples[1:]):
        require(x < xx+eps and y+eps > yy, 'order')
    print('Frontier consistency (floating-point only), samples =', len(samples))


def orbit_two():
    for i, u, j, v in product(range(2), repeat=4):
        direct = int(i == j and 1-u == 1-v) + int(i == 1-v and 1-u == j)
        predicted = int(i == u and j == v) + 2*int((i,u,j,v) in [(0,1,0,1),(1,0,1,0)])
        require(direct == predicted, 'W2')
    print('W2 basis exchange: all 16 coefficients checked exactly.')


if __name__ == '__main__':
    certify()
    plot_samples()
    orbit_two()
    print('PASS. The boundary proof is in the note.')
