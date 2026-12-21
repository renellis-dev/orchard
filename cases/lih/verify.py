# SPDX-License-Identifier: MIT
"""Exact certificate for the 630 nonidentity Pauli words of Zenodo 23202274, LiH.
Python >= 3.10, no packages, network access, optimizer or preprocessing required.
Run python -I -S verify.py. Run with --self-test to test deliberate corruption.
Canonical data and license are documented in README.md and SOURCE-LICENSE.
"""

import hashlib
import itertools as it
import json
import sys
from collections import Counter
from pathlib import Path

if not __debug__:
    raise SystemExit("Do not pass -O: the checker uses assertions")
HERE = Path(__file__).resolve().parent
INPUT = "86da70308552850a56045fdae64003b3760980d8b365056306802e18f9999d6f"
AUTHOR = "d60b92305d1a9ac1dc1e51e279a58917e76292ea5ed32b46f96318842c9fba8c"


def load(name):
    assert name == "LiH"
    buf = (HERE / "lih_jw.json").read_bytes()
    assert hashlib.sha256(buf).hexdigest() == INPUT
    items = json.loads(buf, object_pairs_hook=list)
    seq = [s for s, c in items]
    assert len(seq) == len(set(seq)) == 630
    assert all(
        set(s) <= set("IXYZ") and len(s) == 12 and s != "I" * 12 and c[0] != 0 and c[1] == 0
        for s, c in items
    )
    return seq, hashlib.sha256("\n".join(sorted(seq)).encode("ascii")).hexdigest()


def conflict(x, y):
    return sum(a != b and a != "I" and b != "I" for a, b in zip(x, y)) % 2


def graphs(seq):
    f = [0] * len(seq)
    for i, j in it.combinations(range(len(seq)), 2):
        if conflict(seq[i], seq[j]):
            f[i] |= 1 << j
            f[j] |= 1 << i
    return (f,)


def grouping(filename):
    b = (HERE / filename).read_bytes()
    if filename == "published18.txt":
        assert hashlib.sha256(b).hexdigest() == AUTHOR
    return [line.split() for line in b.decode("ascii").splitlines()]


def upper(words, groups, k):
    assert len(groups) == k and all(groups)
    assert sorted(it.chain.from_iterable(groups)) == sorted(words), "not an exact partition"
    for j, g in enumerate(groups):
        for a, b in it.combinations(g, 2):
            assert not conflict(a, b), ("noncommuting", j, a, b)


def check_gate_tables():
    # Check the CX conjugation table by applying each operator to all basis
    # vectors of its two wires. Powers of i are integers modulo 4.
    H = {"I": ("I", 1), "X": ("Z", 1), "Z": ("X", 1), "Y": ("Y", -1)}
    S = {"I": ("I", 1), "X": ("Y", 1), "Y": ("X", -1), "Z": ("Z", 1)}

    # H and S are direct elementary identities. For CX, construct explicitly.
    def act(word, state):
        a, b = state
        phase = 0
        dest = []
        for c, t in zip(word, (a, b)):
            if c in "YZ":
                phase += 2 * t
            if c == "Y":
                phase += 1
            dest.append(t ^ int(c in "XY"))
        return dest[0], dest[1], phase % 4

    def operator(w, conj, negative):
        out = []
        for a, b in it.product(range(2), repeat=2):
            u, v, j = act(w, (a, b ^ a if conj else b))
            out.append((u, v ^ u if conj else v, (j + 2 * negative) % 4))
        return tuple(out)

    letters = ["".join(t) for t in it.product("IXYZ", repeat=2)]
    tab = {operator(s, False, z): (s, (-1) ** z) for s in letters for z in [0, 1]}
    CX = {s: tab[operator(s, True, 0)] for s in letters}
    return {"H": H, "S": S, "CX": CX}


def check_settings(groups, settings):
    tables = check_gate_tables()
    assert len(groups) == len(settings)
    counts = Counter()
    for rows, construction in zip(groups, settings):
        assert len(rows) == len(construction["z"])
        for gate in construction["gates"]:
            tag, *ids = gate
            assert tag in tables and len(ids) == len(set(ids)) == 1 + (tag == "CX")
            assert all(type(j) == int and 0 <= j < 12 for j in ids)
            counts[tag] += 1
        for w, z in zip(rows, construction["z"]):
            arr = list(w)
            phase = 1
            for tag, *ids in construction["gates"]:
                key = "".join(arr[j] for j in ids)
                v, q = tables[tag][key]
                for j, a in zip(ids, v):
                    arr[j] = a
                phase *= q
            assert set(arr) <= set("IZ") and z == ("+" if phase == 1 else "-") + "".join(arr), (
                "wrong Clifford witness"
            )
    return dict(counts)


Q = range(4)
P = list(it.permutations(Q))
E = list(it.combinations(Q, 2))
R = [(0, 1), (2, 3), (0, 2), (1, 3), (0, 3), (1, 2)]


def label(s):
    # Solve for generator incidences on each wire over GF(2).
    x = [c in "XY" for c in s]
    z = [c in "ZY" for c in s]
    y = [(z[i] + sum(x[i + 1 :])) % 2 for i in range(len(s))]
    return frozenset(
        (i // 2, (i % 2) * 2 + q)
        for i in range(len(s))
        for q in [0, 1]
        if (x[i] * (1 - q) + y[i]) % 2
    )


def witness():
    ss, sha = load("LiH")
    index = {label(s): i for i, s in enumerate(ss)}
    assert len(index) == len(ss)
    orbital = (0, 1, 2, 5, 3)

    def find(tuples):
        return index[frozenset((orbital[v], j) for j, v in tuples)]

    words = list(it.product(Q, repeat=4))
    core = [find(enumerate(w)) for w in words]
    aux = [
        find([(p, x), (q, y)] + [(j, 4) for j in Q if j not in (p, q)])
        for p, q in R
        for x, y in it.product(Q, repeat=2)
    ]
    pair = [
        find([(p, x) for x in a] + [(q, y) for y in b])
        for p, q in R[:2]
        for a, b in it.product(E, repeat=2)
    ]
    whole = core + aux + pair
    assert len(set(whole)) == len(whole) == 424
    adj = graphs([ss[i] for i in whole])[0]
    return adj, words, sha, whole


def full(adj):
    # Each 64-vertex slice can use at most four vertices per FC group.
    # Enumerate independent subsets within it, then join the four lists
    # under compatibility, using original conflicts even for the final join.
    slices = []

    def independent(mask, chosen=0):
        n = chosen.bit_count()
        assert n <= 4
        if n == 4:
            assert not mask
            yield chosen
        while mask and mask.bit_count() + n >= 4:
            bit = mask & -mask
            i = bit.bit_length() - 1
            mask ^= bit
            yield from independent(mask & ~adj[i], chosen | bit)

    for i in Q:
        slice1 = list(independent(((1 << 64) - 1) << (64 * i)))
        assert len(slice1) == 720
        slices.append(slice1)

    def search(k, masks, union):
        if k == 4:
            yield union
            return
        avail = masks[k]
        while avail:
            bit = avail & -avail
            avail ^= bit
            x = slices[k][bit.bit_length() - 1]
            nextmask = masks.copy()
            for j in range(k + 1, 4):
                nextmask[j] &= good[k, j][x]
                if not nextmask[j]:
                    break
            else:
                yield from search(k + 1, nextmask, union | x)

    good = {}
    for i, j in E:
        target = slices[j]
        good[i, j] = {}
        for x in slices[i]:
            bad = 0
            t = x
            while t:
                a = t & -t
                t -= a
                bad |= adj[a.bit_length() - 1]
            good[i, j][x] = sum(1 << k for k, value in enumerate(target) if not bad & value)
    yield from search(0, [(1 << 720) - 1] * 4, 0)


def masks():
    def encode(seq):
        return sum(1 << (4 * i + j) for i, j in enumerate(seq))

    def ed(p):
        return sum(
            1 << (6 * i + E.index(tuple(sorted((p[a], p[b]))))) for i, (a, b) in enumerate(E)
        )

    permutations = {encode(p): ed(p) for p in P}
    halves = {}
    for a, b in it.product(E, repeat=2):
        m = sum(1 << (4 * i + j) for i, j in it.product(Q, repeat=2) if (i in a) == (j in b))
        halves[m] = halves.get(m, 0) | (1 << (6 * E.index(a) + E.index(b)))
    assert len(permutations) == 24 and len(halves) == 18
    return permutations, halves


def classify(adj, words, pr, ha):
    head = Counter()
    for u in full(adj):
        rows = [w for i, w in enumerate(words) if u >> i & 1]
        assert len(rows) == 16
        types = ""
        for z, (x, y) in enumerate(R):
            occ = Counter(4 * w[x] + w[y] for w in rows)
            supp = sum(1 << i for i in occ)
            # Which auxiliary vertices are individually possible in the group?
            single = sum(1 << j for j in range(16) if not adj[256 + 16 * z + j] & u)
            double = (
                sum(1 << j for j in range(36) if not adj[352 + 36 * z + j] & u)
                if z < 2
                else None
            )
            if supp in pr:
                assert (
                    set(occ.values()) == {4}
                    and single == supp
                    and (z >= 2 or double == pr[supp])
                )
                types += "P"
            elif supp in ha:
                assert (
                    set(occ.values()) == {2} and not single and (z >= 2 or double == ha[supp])
                )
                types += "H"
            else:
                assert len(occ) == 16 and not single and not double
                types += "U"
        head[types] += 1
    assert head == Counter({"PPUUUU": 576, "UUPPUU": 576, "UUUUPP": 576, "HHHHHH": 2592})
    return head


def possibilities(k, t, pr, ha):
    # Enumerate multisets of half projections FIRST (one of 18 options per H).
    # The incidence equation determines the sum of all permutation matrices.
    # Relabel B, D, and the product groups so that a chosen first AB/CD
    # permutation pair consists of two identities. Preserve repeated maps.
    perms = list(pr)
    goal = (1 << 36) - 1
    assert perms[0] == sum(1 << (5 * i) for i in Q)
    for hh in it.combinations_with_replacement(ha, t):
        slots = [k + t - 2 * sum((m >> j) & 1 for m in hh) for j in range(16)]
        if not all(x % 4 == 0 and x >= 4 for x in slots):
            continue
        rem = tuple(x // 4 - ((perms[0] >> j) & 1) for j, x in enumerate(slots))
        missing = goal & ~pr[perms[0]]
        for h in hh:
            missing &= ~ha[h]

        def pick(counts, deficit, minix, res):
            left = k - len(res)
            if deficit.bit_count() > 6 * left:
                return
            if left == 0:
                assert not sum(counts)
                yield res
                return
            avail = sum(1 << i for i, c in enumerate(counts) if c)
            for i in range(minix, len(perms)):
                q = perms[i]
                if q & avail != q:
                    continue
                take = list(counts)
                for j, v in enumerate(P[i]):
                    take[4 * j + v] -= 1
                yield from pick(take, deficit & ~pr[q], i, res + (q,))

        yield from pick(rem, missing, 0, (perms[0],))


def permutation_clash(maps):
    return sum(1 << i for i, (a, b) in enumerate(it.combinations(maps, 2)) if a & b)


def verify():
    adj, words, sha, sample = witness()
    pr, ha = masks()
    hist = classify(adj, words, pr, ha)
    # Need k,l,m>=4 by single-vertex capacity, k+t, l+t, m+t even by
    # coverage of each core cell, 6k+2t >=36 by double-vertex capacity.
    cases = sorted(
        {
            (k, t)
            for k, l, m, t in it.product(range(17), repeat=4)
            if k + l + m + t == 16
            and min(k, l, m) >= 4
            and all((n + t) % 2 == 0 for n in (k, l, m))
            and 6 * k + 2 * t >= 36
        }
    )
    detailed = []
    for k, t in cases:
        choices = set(possibilities(k, t, pr, ha))
        if not choices:
            detailed.append([k, t, 0, 0, 0])
            continue
        # Overlapping cells in AB and CD would force a core vertex to have
        # TWO colors, since each product group uses every pair of its cells.
        # Compute all clash graphs for the CD orderings, both maps anchored.
        first = {permutation_clash(q) for q in choices}
        others = {
            permutation_clash((q[0],) + perm)
            for q in choices
            for perm in it.permutations(q[1:])
        }
        assert all(g & h for g in first for h in others)
        detailed.append([k, t, len(choices), len(first), len(others)])
    return dict(sha=sha, vertices=sample, shapes=hist, projection_cases=detailed, lower=17)


def negative_tests(words, groups, settings):
    from copy import deepcopy

    def reject(fn):
        try:
            fn()
        except AssertionError:
            return
        raise AssertionError("an invalid witness was accepted")

    reject(lambda: upper(words, groups[:16], 16))
    g = deepcopy(groups)
    g[0][0] = g[1][0]
    reject(lambda: upper(words, g, 17))
    g = deepcopy(groups)
    for k in range(1, 17):
        if any(conflict(w, g[0][0]) for w in g[k][1:]):
            g[0][0], g[k][0] = g[k][0], g[0][0]
            break
    reject(lambda: upper(words, g, 17))
    n = deepcopy(settings)
    z = n[0]["z"][0]
    n[0]["z"][0] = ("+" if z[0] == "-" else "-") + z[1:]
    reject(lambda: check_settings(groups, n))
    print("Rejected missing groups, a duplicate, a conflict and a flipped phase.")


def main():
    ss, sha = load("LiH")
    edges = graphs(ss)[0]
    assert sum(v.bit_count() for v in edges) == 2 * 76272
    print("Input 630 words; 76272 anticommuting pairs; support SHA-256", sha)
    allsettings = json.loads((HERE / "settings.json").read_text("utf8"))
    for file, count in [("published18.txt", 18), ("group17.txt", 17), ("reference17.txt", 17)]:
        groups = grouping(file)
        upper(ss, groups, count)
        counts = check_settings(groups, allsettings[file])
        print(file, len(groups), "nonempty groups. Diagonalization checked.", counts)
    if "--self-test" in sys.argv:
        negative_tests(ss, grouping("group17.txt"), allsettings["group17.txt"])
    report = verify()
    assert (
        report["sha"] == sha and report["lower"] == 17 and len(set(report["vertices"])) == 424
    )
    print(
        "Induced witness",
        len(report["vertices"]),
        "vertices, classification",
        dict(report["shapes"]),
    )
    print("Projection counts [k,t,sets,left,right]", report["projection_cases"])
    print("No 16-color cover. Exact minimum is 17.")


if __name__ == "__main__":
    main()
