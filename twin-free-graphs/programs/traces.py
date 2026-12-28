"""Finite tests for Sections 3 and 4 of twin-free.tex. Python 3.10+, no dependencies."""
from collections import Counter
from fractions import Fraction
from itertools import combinations, permutations
from math import prod


def bits(s):
    while s:
        b = s & -s
        yield b.bit_length() - 1
        s -= b


def subsets(s):
    x = s
    while True:
        yield x
        if not x:
            break
        x = (x - 1) & s


def graph(n, edges):
    g = [0] * n
    for a, b in edges:
        assert a != b
        g[a] |= 1 << b
        g[b] |= 1 << a
    return tuple(g)


def valid(g, s):
    return not any(g[v] & s for v in bits(s))


def maximal(g, s):
    return [t for t in subsets(s)
            if valid(g, t) and all(g[v] & t for v in bits(s ^ t))]


def bip(g, s):
    return any(valid(g, t) and valid(g, s ^ t) for t in subsets(s))


def edges(g):
    return [(v, w) for v, w in combinations(range(len(g)), 2) if g[v] >> w & 1]


def all_triangle_free(n):
    if not n:
        yield ()
        return
    for g in all_triangle_free(n - 1):
        for s in subsets((1 << (n - 1)) - 1):
            if valid(g, s):
                yield tuple(u | ((s >> i & 1) << (n - 1)) for i, u in enumerate(g)) + (s,)


def proof_tests(g, counts):
    n = len(g)
    vset = (1 << n) - 1
    counts['triangle-free'] += 1
    family = maximal(g, vset)
    k = len(family)
    for a in subsets(vset):
        if not valid(g, a) or len({g[v] for v in bits(a)}) != a.bit_count():
            continue
        traces = {a & m for m in family}
        assert len(traces - {0}) >= a.bit_count()
        if all(g[v] for v in bits(a)):
            assert len(traces) >= a.bit_count() + 1
        counts['traces'] += 1
    if len(set(g)) != n:
        return
    assert k >= n // 2 + 1
    if 0 in g:
        return
    counts['eligible'] += 1
    assert 2 * (k - 1) >= n
    if 2 * (k - 1) == n:
        assert bip(g, vset)
        counts['even equality'] += 1
    for v, b in enumerate(g):
        if b.bit_count() != min(x.bit_count() for x in g):
            continue
        c = vset ^ (1 << v) ^ b
        assert all(g[x] & c for x in bits(c))
        h = len({g[x] & c for x in bits(c)})
        q = k - len(maximal(g, c))
        assert q >= max(b.bit_count(), c.bit_count() - h + 1)
        if q == b.bit_count():
            assert len({m & b for m in family if m & b}) == q
            assert valid(g, c & ~sum_or(g[x] for x in bits(b)))
        for order in permutations(bits(b)):
            p = c | (1 << v)
            for i, u in enumerate(order):
                d = g[u] & p
                r = p ^ d
                split = {g[x] & p for x in bits(d & c)} & {g[y] & p for y in bits(r & c)}
                nxt = p | (1 << u)
                gain = len(maximal(g, nxt)) - len(maximal(g, p))
                new = set(maximal(g, r)) - set(maximal(g, p))
                assert gain == len(new) and gain >= len(split) + (i == 0)
                if 2 * (k - 1) == n:
                    assert gain == len(split) + (i == 0)
                counts['insertions'] += 1
                p = nxt


def sum_or(rows):
    a = 0
    for r in rows:
        a |= r
    return a


def k4free(g, s):
    return all(valid(g, g[x] & g[y] & s) for x, y in edges(g) if s >> x & 1 and s >> y & 1)


def monomials(g, a, vset):
    # Rank over Q. Lex order within equal sizes is by the increasing bit masks.
    chosen = set()
    pivots = {}
    for t in sorted(subsets(vset ^ a), key=lambda x: (x.bit_count(), x)):
        row = [Fraction(int(t & g[x] == t)) for x in bits(a)]
        for j in range(len(row)):
            if not row[j]:
                continue
            if j in pivots:
                row = [x - row[j] * y for x, y in zip(row, pivots[j])]
            else:
                pivots[j] = [x / row[j] for x in row]
                chosen.add(t)
                break
    return chosen


def basis_test(g, counts):
    vset = (1 << len(g)) - 1
    if not k4free(g, vset) or len(set(g)) != len(g):
        return
    mis = maximal(g, vset)
    a = max(mis, key=int.bit_count)
    family = monomials(g, a, vset)
    assert len(family) == a.bit_count()
    dictionary = {x for x in family if valid(g, x)}
    assert len(dictionary) <= len(mis)
    for t in family:
        assert all(x in family for x in subsets(t))
        assert all(valid(g, t & g[v]) for v in bits(t))
    # Exact expectation of each predictable product, including zero-probability branches.
    products = Counter()
    for t in family:
        factors = {}
        live = family.copy()
        for v in bits(vset ^ a):
            m = 1 << v
            pos = {x for x in live if x & m}
            if t & m:
                factors[v] = Fraction(len(live), len(pos))
                live = pos
            else:
                live -= pos
        assert live == {t}
        for i in dictionary:
            if i & t == i:
                products[i] += prod(factors[v] for v in bits(i))
    assert all(0 < products[i] <= len(family) for i in dictionary)
    counts['bases'] += 1
    counts['product bounds'] += len(dictionary)


def main():
    c = Counter()
    for n in range(7):
        for g in all_triangle_free(n):
            proof_tests(g, c)
    for n in range(1, 6):
        pairs = list(combinations(range(n), 2))
        for mask in range(1 << len(pairs)):
            basis_test(graph(n, [pairs[j] for j in bits(mask)]), c)
    print(dict(c))
    for g in all_triangle_free(7):
        if 0 not in g and len(set(g)) == 7 and len(maximal(g, 127)) == 5 and not bip(g, 127):
            print('odd equality', edges(g), [list(bits(m)) for m in maximal(g, 127)])
            break
    else:
        raise AssertionError('missing odd example')
    c5 = graph(5, [(u, (u+1) % 5) for u in range(5)])
    for m in range(1, 5):
        h = graph(m, [(v, v+1) for v in range(m-1)])
        tests = list(range(1, 1 << m))
        big = graph(m + len(tests), edges(h) + [(x, m+j) for j,t in enumerate(tests) for x in bits(t)])
        assert len(set(big)) == len(big) and k4free(big, (1 << len(big)) - 1)
        assert len(maximal(big, (1 << len(big)) - 1)) == sum(valid(h, s) for s in subsets((1 << m)-1))
    # Sharp counterexamples to dropping the two structural assumptions.
    assert len(maximal(graph(3, [(0, 1)]), 7)) == 2  # one isolate
    assert len(maximal(graph(4, [(0, 1), (1, 2), (2, 3), (3, 0)]), 15)) == 2  # twins
    assert len(maximal(c5, 31)) == 5
    print('4 subset constructions and boundary checks passed')


if __name__ == '__main__':
    main()
