#!/usr/bin/env python3
"""Exact tests of the lemma on two weights and of the formulas in its proof. Standard library only.

For all closed degrees s < s' <= 2 s with s <= 6, all m_1, m_2 with m_1 + m_2 <= 11 and all
3 <= k < m_1 + m_2, the weights are constructed as in the paper and all stated properties are
checked. This is a test and not a part of the proof, which is verified in Lean.
"""
from fractions import Fraction as F
from math import comb

count = {"cases": 0, "levels": 0, "left": 0, "right": 0, "replaced": 0}


def coefficients(s, t, m1, m2):
    return [sum(comb(m2, h) * t**h * comb(m1, j - h) * s ** (j - h) for h in range(j + 1))
            for j in range(m1 + m2 + 2)]


def check(s, t, m1, m2, k):
    m, d, x = m1 + m2, t - s, F(t - s, s)
    theta = x * x / ((m + x) * (m - 1))
    b = coefficients(s, t, m1, m2)
    q = F((k + 1) * b[k + 1], b[k])
    mu = (s * m1 + t * m2 - s * k - q) / d
    L, R = max(0, k - m1), min(m2, k)
    P = lambda h: t * (k - h) * (m2 - h)
    Q = lambda h: s * h * (m1 - k + h)
    f = lambda h: x / (m + x * (k - h))
    g = {}
    for h in range(L, R):
        g[h] = (d * (mu - h) + (Q(h) * g[h - 1] if h > L else 0)) / P(h)
        assert 0 <= g[h] <= f(h)
    assert -Q(R) * g[R - 1] == d * (mu - R)
    z = {h: g[h + 1] - g[h] for h in range(L, R - 1)}
    sigma = x * g[R - 1] / (m - 1)
    assert sigma <= theta and all(0 <= v <= sigma for v in z.values())
    zL, zR = z.get(L, 0), z.get(R - 2, 0)
    for h in range(L - 1, -1, -1):
        g[h] = g[h + 1] - theta
    for h in range(R, k):
        g[h] = g[h - 1] + sigma
    for h in range(k + 1):
        right = d * (mu - h) - (P(h) * g.get(h, 0) - Q(h) * g.get(h - 1, 0))
        if h < L:
            u = L - 1 - h
            count["left"] += 1
            assert right == (u + 1) * (P(L + 1) * (theta - zL) + (u + 2) * (
                s * (m - 1) * theta - d * g[L] + d * (m - L + u) * theta))
        elif h > R:
            u = h - R - 1
            count["right"] += 1
            assert right == (u + 1) * (Q(R - 1) * (sigma - zR) + (u + 2) * (
                s * (m - 1) * sigma - d * g[R - 1] + d * (k - h) * sigma))
        else:
            assert right == 0
        assert right >= 0
    assert all(0 <= v <= x / m for v in g.values())
    U = [1 - (k - h) * g.get(h, 0) for h in range(k + 1)]
    V = [1 + h * g.get(h - 1, 0) for h in range(k + 1)]
    for j in range(k + 1):
        if V[j] > (1 + x) * U[j]:
            assert R == m2 <= j < k
            count["replaced"] += 1
            U[j:] = [V[j] / (1 + x)] * (k + 1 - j)
            V[j:] = [V[j]] * (k + 1 - j)
            break
    T = [v - u for u, v in zip(U, V)]
    for h in range(k + 1):
        count["levels"] += 1
        assert t * (m2 - h) * U[h] + s * (m1 - k + h) * V[h] >= q
        assert U[h] <= V[h] and 1 <= V[h] <= (1 + x) * U[h]
        c = max(0, T[h] - T[h - 1]) if h else 0
        assert c <= (k - 1) * theta
        if c:
            assert (2 * k - h) * U[h] >= k - h * (k - h) * theta
        C, M = t * c / d, t * (m - 1) * theta / d
        assert C <= F(1, 2) and C + M <= 1 and M + (k - 2) * s * theta / d <= F(1, 2)
        assert h < 2 or U[h] >= min(h, 3) * C
    for h in range(k + 2):
        assert (h * U[h - 1] if h else 0) + ((k + 1 - h) * V[h] if h <= k else 0) <= k + 1
    count["cases"] += 1


for s in range(1, 7):
    for t in range(s + 1, 2 * s + 1):
        for m1 in range(1, 11):
            for m2 in range(1, 12 - m1):
                for k in range(3, m1 + m2):
                    check(s, t, m1, m2, k)
print(*(f"{key} {value}" for key, value in count.items()), sep="\n")
