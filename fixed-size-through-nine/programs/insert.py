"""Insertion weights for closed degrees 5,...,10 and ranks 4,...,21 (Section 6).

Exact integers, standard library only. Usage: insert.py [k ...]
"""
import sys
from fractions import Fraction as F
from itertools import combinations_with_replacement as multisets
from math import comb, lcm
from multiprocessing import Pool

S = range(5, 11)


def multiply(p, x):
    return [a + x * b for a, b in zip(p, [0] + p)]


def divide(p, x):
    c = p.copy()
    for i in range(1, len(c)):
        c[i] -= x * c[i - 1]
    return c


def vectors(A, k, matrix):
    """For i in S the numbers lcm*(k+1)*[z^r](1+5z)^(r+1) P_{A,i}(z), r = 0..k."""
    poly = [1] + [0] * k
    for x in A:
        poly = multiply(poly, x)
    v = [sum(a * b for a, b in zip(row, poly)) for row in matrix]
    for x in A:
        if x != 5:
            v = divide(v, x - 5)
    v = divide(v, -5)
    return [divide(v, y - 5) for y in S]


def check(k):
    common = lcm(*range(1, k + 2))
    matrix = [[comb(k - j, r - j) * (-5) ** (r - j) * (k + 1) * (common // (k + 1 - j)) for j in range(r + 1)]
              for r in range(k + 1)]
    W = {A: vectors(A, k, matrix) for A in multisets(S, k)}
    least = F(100)
    for l, limit in ((1, 10 * (k + 1)), (2, 20 * k - 10)):
        if l == 2:
            for A, V in W.items():
                W[A] = [divide(v, -5) for v in V]
        err = {(i, j): [0] * (k + 1) for i in S for j in range(5, i)}  # in units of 1/60
        two = {(i, s): [10**150] * (k + 1) for i in S for s in S}
        three = {(i, s): [10**150] * (k + 1) for i in S for s in S}
        for A, V in W.items():
            for i in set(A):
                rest = list(A)
                rest.remove(i)
                for j in range(5, i):
                    Z = W[tuple(sorted(rest + [j]))]
                    row, factor = err[i, j], 60 // (i - j)
                    for r, (a, b, c, d) in enumerate(zip(V[j - 5], V[i - 5], Z[j - 5], Z[i - 5])):
                        loss = (a - b - c + d) * factor
                        if loss > row[r]:
                            row[r] = loss
                for s in S:
                    x, y = two[i, s], three[i, s]
                    for r, (a, b) in enumerate(zip(V[i - 5], V[s - 5])):
                        if 2 * a - b < x[r]:
                            x[r] = 2 * a - b
                        if 3 * a - b < y[r]:
                            y[r] = 3 * a - b
        for r in range(k + 1):
            scale = comb(r + l, r) * 5**r * common
            cost = {i: (i - 2) * max([err[i, j][r] for j in range(5, i)] + [0]) for i in S}
            for i in S:
                for s in S:
                    back = err[s, i][r] * (limit - s + 8 * (k - 2)) if i < s else 0
                    spare = [F(two[i, s][r] * 30 * (k - 1) - back, 30 * (k - 1) * scale)]
                    if k > 4:
                        spare.append(F(three[i, s][r] * 20 - cost[i], 20 * scale))
                    assert min(spare) >= 0, (k, l, r, i, s)
                    least = min(least, *spare)
            if k == 4:
                for A, V in W.items():
                    net = sorted(60 * V[i - 5][r] - cost[i] for i in A)
                    spare = F(sum(net[:3]) - 60 * max(v[r] for v in V), 60 * scale)
                    assert net[0] >= 0 and spare >= 0, (A, l, r)
                    least = min(least, spare)
    return k, len(W), least


if __name__ == "__main__":
    assert __debug__
    ranks = [int(x) for x in sys.argv[1:]] or list(range(4, 22))
    with Pool() as pool:
        out = sorted(pool.imap_unordered(check, sorted(ranks, reverse=True)))
    for k, n, least in out:
        print("rank", k, "lists", n, "least spare", least)
    print("lists", sum(n for _, n, _ in out), "least spare", min(x for _, _, x in out))
