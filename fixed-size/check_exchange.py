#!/usr/bin/env python3
"""Exact tests of the exchanges in the fixed-size paper. Standard library only.

For random small graphs of maximum degree at most eight and every independent
set, form the marks and the three kinds of payment. Check the number of
circuits, legality of every exchange and the incoming loads used in the proof.
These are finite tests of the written argument, not part of the proof.
"""
from collections import defaultdict
from fractions import Fraction as Q
from itertools import combinations
import random

W = {3: Q(1), 4: Q(1, 2), 5: Q(1, 4)}


def independent_sets(n, nb):
    out = [frozenset()]
    for v in range(n):
        out += [I | {v} for I in out if not (I & nb[v])]
    return out


def marks(I, n, nb, s):
    hit = [I & nb[v] for v in range(n)]
    prim = {z: hit[z] for z in range(n) if z not in I and s[z] in (3, 4)
            and len(hit[z]) == 2 and all(s[a] >= 5 for a in hit[z])}
    X = frozenset().union(*prim.values()) if prim else frozenset()
    aux = {z: hit[z] for z in range(n) if z not in I and s[z] == 5
           and len(hit[z]) == 2 and all(s[a] >= 8 for a in hit[z]) and hit[z] <= X}
    return hit, prim, {**prim, **aux}, X


def circuits(M):
    """Nonempty C, minimal for inclusion with |V(C)| <= |C|."""
    found = []
    for r in range(1, len(M) + 1):
        for C in combinations(sorted(M), r):
            if any(D <= set(C) for D in found):
                continue
            if len(frozenset().union(*(M[z] for z in C))) <= r:
                found.append(set(C))
    return found


def test(n, edges, stat):
    nb = [set() for _ in range(n)]
    for a, b in edges:
        nb[a].add(b)
        nb[b].add(a)
    s = [len(x) + 1 for x in nb]
    assert max(s) <= 9
    circuit_load, private_load = defaultdict(Q), defaultdict(int)
    sets = independent_sets(n, nb)
    stat["sets"] += len(sets)
    for I in sets:
        hit, prim, M, X = marks(I, n, nb, s)
        if not M or len(M) > 13:
            continue
        cs = circuits(M)
        assert len(cs) >= len(M) - len(X)
        paid = Q(0)
        for C in cs:
            V = frozenset().union(*(M[z] for z in C))
            assert len(V) == len(C) >= 2
            if any(nb[y] & C for y in C):
                stat["conflicts"] += 1
                continue
            J = (I - V) | C
            assert len(J) == len(I) and not any(nb[y] & J for y in J)
            p = Q(1)
            for z in C:
                p *= W[s[z]]
            paid += p
            for x in V:
                assert J & nb[x] == {z for z in C if x in M[z]}
                assert len(J & nb[x]) == 2 and x not in marks(J, n, nb, s)[2]
                circuit_load[J, x] += p
            stat["circuits"] += 1
        assert paid >= sum(W[s[z]] for z in M) - len(X)
        for a in X:
            u = min((z for z in prim if a in prim[z]), key=lambda z: (s[z], z))
            e, = prim[u] - {a}
            t = sum(a in M[z] for z in M)
            use = [y for y in nb[a] if y not in M and y not in nb[u]]
            assert len(use) >= s[a] - 1 - t - (s[u] - 3)
            for y in use:
                if len(hit[y]) >= 2:
                    stat["direct"] += 1
                    continue
                J = (I - {a, e}) | {u, y}
                assert len(J) == len(I) and not any(nb[q] & J for q in J)
                assert J & nb[a] == {u, y}
                private_load[J, a, u] += 1
                stat["private"] += 1
    for (J, x), p in circuit_load.items():
        assert p <= 1
        stat["tight"] += p == 1
    for (J, x, u), m in private_load.items():
        assert m <= s[u] - 2
        stat["double"] += m == 2


def bipartite(rng):
    """High vertices, low labels of ordinary degree 2 to 4, and leaves to fill."""
    h = rng.randint(2, 5)
    low = rng.randint(h, 9)
    edges, deg = set(), [0] * (h + low)
    for z in range(h, h + low):
        r = min(h, rng.choice((2, 2, 3, 3, 4)))
        for a in rng.sample(range(h), r):
            if deg[a] < 8:
                edges.add((a, z))
                deg[a] += 1
                deg[z] += 1
    for _ in range(rng.randint(0, 3)):
        a, b = sorted(rng.sample(range(h, h + low), 2))
        if (a, b) not in edges and deg[a] < 4 and deg[b] < 4:
            edges.add((a, b))
            deg[a] += 1
            deg[b] += 1
    n = h + low
    for a in range(h):
        want = rng.choice((4, 7, 8, 8))
        while deg[a] < want and n < 19:
            edges.add((a, n))
            deg[a] += 1
            n += 1
    return n, edges


def main():
    rng, stat = random.Random(20261227), defaultdict(int)
    for _ in range(260):
        test(*bipartite(rng), stat)
        stat["graphs"] += 1
    for key in ("graphs", "sets", "direct", "private", "double", "circuits", "conflicts", "tight"):
        print(key, stat[key])


if __name__ == "__main__":
    main()
