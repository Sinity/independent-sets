"""Spot checks of the identities in fixed-size.tex on random graphs. Not part of the proof.

Exact arithmetic, standard library only, fixed seed.
"""
import random
from fractions import Fraction as F
from itertools import combinations, combinations_with_replacement as multisets
from math import comb


def graph(sizes, steps, rng):
    """Disjoint cliques of these sizes, changed by random exchanges of two edges."""
    n, edges, at = sum(sizes), set(), 0
    for s in sizes:
        edges |= {frozenset(e) for e in combinations(range(at, at + s), 2)}
        at += s
    for _ in range(steps):
        if len(edges) < 2:
            break
        e, f = rng.sample(sorted(edges, key=sorted), 2)
        (a, b), (c, d) = sorted(e), rng.sample(sorted(f), 2)
        if len({a, b, c, d}) == 4 and frozenset((a, c)) not in edges and frozenset((b, d)) not in edges:
            edges -= {e, f}
            edges |= {frozenset((a, c)), frozenset((b, d))}
    N = [set() for _ in range(n)]
    for a, b in map(sorted, edges):
        N[a].add(b)
        N[b].add(a)
    return N


def levels(N):
    """All independent sets by size, as sorted tuples."""
    out = [[()]]
    while out[-1]:
        out.append([I + (v,) for I in out[-1] for v in range(I[-1] + 1 if I else 0, len(N))
                    if not any(u in N[v] for u in I)])
    return out


def product_poly(sizes):
    b = [1]
    for s in sizes:
        b = [x + s * y for x, y in zip(b + [0], [0] + b)]
    return b


def structure(N, sizes, rng):
    n, s = len(N), [len(x) + 1 for x in N]
    ind, b = levels(N), product_poly(sizes)
    a = [len(x) for x in ind]
    b += [0] * (len(a) + 2)
    a += [0] * (len(b) - len(a))
    for k in range(len(b) - 1):
        assert a[k + 1] * b[k] >= a[k] * b[k + 1], (N, k)
    # signed insertion identity (Section 2)
    for l in range(1, min(5, len(ind))):
        v = rng.randrange(n)
        closed = N[v] | {v}
        free = [sum(not closed & set(I) for I in ind[j]) for j in (l, l - 1)]
        right = 0
        for I in map(set, ind[l]):
            right -= len(I & N[v]) >= 2
            if v in I:
                right += sum(len(I & N[u]) >= 2 for u in N[v])
        assert free[0] + s[v] * free[1] - a[l] == right
    # rank three through induced paths
    if b[3] and len(ind) > 3:
        mu = (n - F(4 * b[4], b[3])) / 3
        W = sum(max(0, len(set(I) & N[z]) - 1) for I in ind[3] for z in range(n))
        P = [(x, z, y) for z in range(n) for x, y in combinations(sorted(N[z]), 2) if y not in N[x]]
        E = sum((s[x] - s[y]) ** 2 for x in range(n) for y in N[x] if x < y)
        assert 4 * (a[4] - a[3] * F(b[4], b[3])) == W + sum(mu - F(s[x] + s[y] + s[z], 3) for x, z, y in P) + F(2 * E, 3)
    # balance identity (Section 3)
    for k in range(1, len(ind) - 1):
        for I in rng.sample(ind[k], min(3, len(ind[k]))):
            I = set(I)
            hits = {v: I & (N[v] | {v}) for v in range(n)}
            c = F(sum(not h for h in hits.values()), k)
            f = [1 / (c + x) for x in s]
            H = sum(sum(f[x] for x in hits[z]) - f[z] for z in range(n) if z not in I and len(hits[z]) > 1)
            private = sum(f[x] - f[z] for z in range(n) if z not in I and len(hits[z]) == 1 for x in hits[z])
            open_ = sum(f[x] - f[z] for z in range(n) if not hits[z] for x in I)
            assert k - sum(f) == H + private + open_ / k


def insertion(sizes, k):
    """Row and column identities for the insertion weights of Section 6."""
    b = product_poly(sizes)
    def w(A, y):
        # coefficient of z^k of B(z)/(1+yz) * integral of prod (t+xz)/(1+xz)
        num = [F(1)]  # num[j] = coefficient of t^(k-j) z^j
        for x in A:
            num = [p + x * q for p, q in zip(num + [0], [0] + num)]
        ser = [q / (k - j + 1) for j, q in enumerate(num)]
        ser = (ser + [F(0)] * (k + 1))[:k + 1]
        for x in sizes:
            ser = [ser[j] + (x * ser[j - 1] if j else 0) for j in range(k + 1)]
        for x in list(A) + [y]:
            for j in range(1, k + 1):
                ser[j] -= x * ser[j - 1]
        return F(k + 1, b[k]) * ser[k]
    degrees = sorted(set(sizes))
    q = F((k + 1) * b[k + 1], b[k])
    for A in multisets(degrees, k):
        assert sum(x * w(A, x) for x in sizes) - sum(x * w(A, x) for x in A) == q
    for U in multisets(degrees, k + 1):
        assert sum(w(U[:i] + U[i + 1:], y) for i, y in enumerate(U)) == k + 1


if __name__ == "__main__":
    assert __debug__
    rng = random.Random(28)
    graphs = 0
    while graphs < 400:
        sizes = [rng.randint(2, 6) for _ in range(rng.randint(2, 5))]
        if sum(sizes) <= 17:
            structure(graph(sizes, 3 * sum(sizes), rng), sizes, rng)
            graphs += 1
    lists = 0
    for _ in range(40):
        sizes = [rng.randint(1, 10) for _ in range(rng.randint(3, 6))]
        insertion(sizes, rng.randint(1, len(sizes) - 1))
        lists += 1
    print("graphs", graphs, "insertion checks", lists)
