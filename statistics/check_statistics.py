#!/usr/bin/env python3
"""Exact rational checks for the paper in this directory. Standard library only.

These are finite checks of the examples and of small cases. They are not used in any proof.
Run: python3 -I -B check_statistics.py
"""
from fractions import Fraction as Q
from itertools import combinations
import random

rng = random.Random(27)


def graph(n, edges):
    adj = [0] * n
    for i, j in edges:
        adj[i] |= 1 << j
        adj[j] |= 1 << i
    return adj


def law(adj, x):
    """Weights of all vertex subsets, zero if not independent, and their sum."""
    n = len(adj)
    w = [Q(0)] * (1 << n)
    w[0] = Q(1)
    for s in range(1, 1 << n):
        b = s.bit_length() - 1
        r = s ^ (1 << b)
        if w[r] and not adj[b] & r:
            w[s] = w[r] * x[b]
    return w, sum(w)


def var(adj, x, f):
    w, z = law(adj, x)
    m = sum(p * t for p, t in zip(w, f)) / z
    return sum(p * (t - m) ** 2 for p, t in zip(w, f) if p) / z


def budget(adj, x):
    n = len(adj)
    return [x[v] / (1 + x[v] + sum(x[u] for u in range(n) if adj[v] >> u & 1)) ** 2 for v in range(n)]


def bits(s):
    while s:
        b = s & -s
        yield b.bit_length() - 1
        s ^= b


def score(w):
    return [sum((w[v] for v in bits(s)), Q(0)) for s in range(1 << len(w))]


def covered(adj):
    out = []
    for s in range(1 << len(adj)):
        c = s
        for v in bits(s):
            c |= adj[v]
        out.append(Q(bin(c).count("1")))
    return out


def cliques(adj, x):
    pos = [v for v in range(len(adj)) if x[v] > 0]
    keep = sum(1 << v for v in pos)
    return all((adj[u] | 1 << u) & keep == (adj[v] | 1 << v) & keep
               for u in pos for v in pos if adj[u] >> v & 1)


def claw_free(adj):
    return not any(not (adj[a] >> b & 1 or adj[a] >> d & 1 or adj[b] >> d & 1)
                   for c in range(len(adj)) for a, b, d in combinations(list(bits(adj[c])), 3))


def gap_matrix(adj, x):
    """Covariance of the vertex indicators minus diag(budget)."""
    n = len(adj)
    w, z = law(adj, x)
    joint = [[Q(0)] * n for _ in range(n)]
    for s, p in enumerate(w):
        if p:
            for i in bits(s):
                for j in bits(s):
                    joint[i][j] += p
    b = budget(adj, x)
    return [[joint[i][j] / z - joint[i][i] * joint[j][j] / z ** 2 - (b[i] if i == j else 0)
             for j in range(n)] for i in range(n)]


def semidefinite(a):
    """Exact test by symmetric elimination."""
    a = [r[:] for r in a]
    n = len(a)
    for k in range(n):
        if a[k][k] < 0 or (a[k][k] == 0 and any(a[k][j] for j in range(k, n))):
            return False
        if a[k][k]:
            for i in range(k + 1, n):
                c = a[i][k] / a[k][k]
                for j in range(k, n):
                    a[i][j] -= c * a[k][j]
    return True


ACT = [Q(0), Q(1, 9), Q(1, 2), Q(1), Q(3), Q(11), Q(60)]
P3 = graph(3, [(0, 1), (1, 2)])
CLAW = graph(4, [(0, 1), (0, 2), (0, 3)])
ONE = [Q(1)] * 3


def examples():
    assert sum(budget(P3, ONE)) == Q(41, 144)
    assert var(P3, ONE, score([Q(1)] * 3)) == Q(2, 5)
    assert var(P3, ONE, score([Q(1), Q(-1), Q(1)])) == Q(26, 25)
    assert var(P3, ONE, covered(P3)) == Q(6, 5)
    x = [Q(1), Q(0), Q(1)]
    assert sum(budget(P3, x)) == var(P3, x, score([Q(1), Q(7), Q(-1)])) == Q(1, 2)
    assert var(P3, x, covered(P3)) == Q(19, 16)
    two = graph(2, [])
    assert var(two, [Q(1)] * 2, [Q(0), Q(1), Q(1), Q(0)]) == Q(1, 4)
    assert sum(budget(two, [Q(1)] * 2)) == Q(1, 2)
    c = Q(100, 101)
    v = var(P3, [Q(10), Q(100), Q(10)], [Q(0), c, Q(1), Q(0), c, c, Q(0), Q(0)])
    assert v == c / 221 < Q(100, 121 ** 2)
    x = [Q(1), Q(8), Q(8), Q(8)]
    assert var(CLAW, x, score([Q(1), Q(0), Q(0), Q(0)])) == Q(729, 730 ** 2) < Q(1, 26 ** 2)
    b = budget(CLAW, x)
    # a diagonal below the covariance matrix whose total exceeds the budget
    m = gap_matrix(CLAW, x)
    shifted = [[m[i][j] + (b[i] - Q(1, 1000) * (i == 0) - (Q(11, 10) * b[1] if i else 0) if i == j else 0)
                for j in range(4)] for i in range(4)]
    assert semidefinite(shifted) and Q(1, 1000) + 3 * Q(11, 10) * b[1] > sum(b)
    print("worked examples: ok")


def small_graphs():
    cases = strict = 0
    for n in range(1, 6):
        pairs = list(combinations(range(n), 2))
        for mask in range(1 << len(pairs)):
            adj = graph(n, [e for i, e in enumerate(pairs) if mask >> i & 1])
            x = [rng.choice(ACT) for _ in range(n)]
            total = sum(budget(adj, x))
            signs = [Q(rng.choice((1, -1))) for _ in range(n)]
            big = [s * (1 + Q(rng.randint(0, 3), 4)) for s in signs]
            cl = cliques(adj, x)
            pos = [v for v in range(n) if x[v] > 0]
            for w in (signs, big):
                d = var(adj, x, score(w)) - total
                equal = cl and all(abs(w[v]) == 1 for v in pos) and all(
                    w[u] == w[v] for u in pos for v in pos if adj[u] >> v & 1)
                assert d >= 0 and (d == 0) == equal
                cases += 1
                strict += d > 0
            d = var(adj, x, covered(adj)) - total
            assert d >= 0 and (d == 0) == all(adj[v] == 0 for v in pos)
            cases += 1
            strict += d > 0
    print(f"signed scores and covered vertices, with equality: {cases} cases, {strict} strict")


def claws():
    good = 0
    for n in range(1, 6):
        pairs = list(combinations(range(n), 2))
        for mask in range(1 << len(pairs)):
            adj = graph(n, [e for i, e in enumerate(pairs) if mask >> i & 1])
            if claw_free(adj):
                x = [rng.choice(ACT) for _ in range(n)]
                assert semidefinite(gap_matrix(adj, x))
                good += 1
    for n in (6, 7, 8):
        for k in range(12):
            adj = graph(n, [(i, (i + 1) % n) for i in range(n - k % 2)])
            x = [Q(10) ** rng.randint(-2, 3) * rng.randint(1, 5) for _ in range(n)]
            assert semidefinite(gap_matrix(adj, x))
            good += 1
    print(f"claw-free graphs, paths and cycles: covariance minus budget is semidefinite in {good} cases")


def hubs(r, m, s, b, y):
    """Variance over budget for the family with scores 1 and r. Exact."""
    p, c, h = y, s * y, b * y
    t = 1 + p + c
    free = t ** m
    hub = (1 + h) ** 2 - 1
    z = free + hub * (1 + p) ** m
    p0, p1 = free / z, 1 - free / z
    m0 = (p + r * c) / t
    v0 = (p + r * r * c) / t - m0 ** 2
    mb, vb = p / (1 + p), p / (1 + p) ** 2
    u = h / (1 + h)
    q = hub / (1 + h) ** 2
    mh = 2 * u / q
    vh = (2 * u * (1 - u) + 4 * u * u) / q - mh ** 2
    v = p0 * m * v0 + p1 * (m * vb + vh) + p0 * p1 * (m * (m0 - mb) - mh) ** 2
    return v / (m * p / t ** 2 + m * r * r * c / (t + 2 * h) ** 2 + 2 * h / (1 + h + m * c) ** 2)


def hub_family():
    # compare the closed form with direct enumeration on a small member
    r, m, s, b, y = Q(2), 2, Q(1, 2), Q(1, 3), Q(5)
    n = 2 * m + 2
    adj = graph(n, [(m + l, l) for l in range(m)] + [(m + l, 2 * m + k) for l in range(m) for k in (0, 1)])
    x = [y] * m + [s * y] * m + [b * y] * 2
    w = [Q(1)] * m + [r] * m + [Q(1)] * 2
    direct = var(adj, x, score(w)) / sum(a * t * t for a, t in zip(budget(adj, x), w))
    assert direct == hubs(r, m, s, b, y)
    v = hubs(Q(2), 400, Q(1, 2), Q(1, 10), Q(10) ** 120)
    assert Q(1, 4) <= v < 1
    print(f"scores 1 and 2 on the hub family: variance over weighted budget = {float(v):.4f} < 1")


if __name__ == "__main__":
    examples()
    small_graphs()
    claws()
    hub_family()
