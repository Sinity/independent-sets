"""Degree nine: the local account, the rational inequalities and rank three.

Exact arithmetic, standard library only. Section numbers refer to fixed-size.tex.
"""
from fractions import Fraction as F
from itertools import combinations_with_replacement as multisets, product
from math import isqrt

UNIT = 100000
Q = {4: [1875], 5: [8333, 4688], 6: [11979, 7206, 1838, 1225], 7: [14357, 11769, 9156, 6477, 3538],
     8: [16190, 12923, 9546, 5926, 3624], 9: [18992, 13579, 9393, 4946, 1116],
     10: [21429, 14274, 9711, 4958, 2077]}
T = {8: [893, 728, 452], 9: [2532, 2078, 1688, 1038, 160],
     10: [3750, 3128, 2730, 2135, 1710, 1270, 1429, 1905]}
R = {4: [1250], 5: [3125], 6: [4179, 613], 7: [2549, 966], 8: [3102, 1354, 162],
     9: [3797, 2253, 740], 10: [4158, 2955, 1238, 134]}
ETA = 1200
LEAST = {3: 4, 4: 6, 5: 7, 6: 7}  # least closed degree of a hit of a pair label
PLAIN = dict(zip(range(3, 11), [118] * 5 + [1900, 3200, 4400]))
FLAG = dict(zip(range(3, 11), [10500, 14100, 11500, 8400, 6300, 6500, 6100, 5500]))
TWO, THREE = F(1102, 1000), F(116, 100)  # factors for payments that move two or three vertices


def get(table, i, p):
    row = table.get(i, [])
    return row[p] if 0 <= p < len(row) else 0


def top(table, i):
    return max(table.get(i, [0]))


def fits(j, i):
    return j in LEAST and i >= LEAST[j]


def rate(i, j):
    return get(R, i, j - 3)


def weight(j, u, v):
    if (j, u, v) == (5, 0, 0):
        return F(27, 100)
    return min(F(1, 2 ** (j - 3 - u - v)), F(isqrt(1000000 // ((j - 2 - u) * (j - 2 - v))), 1000))


def L(c):
    return 1 + c / 2 + c * c / 30


def thinning():
    count = 0
    for j in LEAST:
        for u, v, k in product(range(j - 2), repeat=3):
            if u + v + k > j - 3:
                continue
            w = weight(j, u, v)
            count += 1
            if (j, k) == (5, 2):
                assert w <= F(1, 4) + F(1, 40)
                continue
            assert w <= F(1, 2**k) and w * w * (j - 2 - u) * (j - 2 - v) <= 1
            if k:
                assert 2 * w * w * (j - 3 - u) * (j - 3 - v) <= 1
    return count


def account():
    """At c = 0, with the factors above, every vertex keeps the reserve per unit of excess."""
    assert L(F(16, 99)) <= TWO and L(F(24, 99)) <= THREE and 2 * L(F(8)) <= 99 * TWO
    types = [(i, p) for i in range(2, 11) for p in range(i - 1)]

    def hit(i, p):
        return (F(11, 30) if i == 2 else F(1, i)) * UNIT - F(get(Q, i, p) + get(T, i, p), i - 1 - p)

    count, least = 0, F(1)

    def record(s, r, value, flag=False):
        nonlocal count, least
        value /= r - 1
        count += 1
        least = min(least, value / UNIT)
        assert value >= (FLAG if flag else PLAIN)[s], (s, r, flag, value)

    for s in range(3, 11):
        for (i, p), (l, q) in multisets(types, 2):
            h = hit(i, p) + hit(l, q) - F(UNIT, s)
            h -= TWO * ((i - 2) * rate(s, i) + (l - 2) * rate(s, l))
            if fits(i, s) and fits(l, s):
                h -= TWO * F(top(Q, s), 2)
            if min(i, l) < s:
                record(s, 2, h, True)
            if not (fits(s, i) and fits(s, l)):
                record(s, 2, h)
                continue
            price = min(get(Q, i, p), get(Q, l, q))
            for u in range(min(s - 3, p) + 1):
                for v in range(min(s - 3 - u, q) + 1):
                    a = h + (p - u) * rate(i, s) + (q - v) * rate(l, s)
                    record(s, 2, a + price * weight(s, u, v))
                    if s == 4 and not u + v:
                        record(s, 2, a + price - ETA)
    for hits in multisets(types, 3):
        h = sum(hit(i, p) for i, p in hits) - F(UNIT, 4)
        if all(i >= 6 for i, _ in hits):
            h += min(get(T, i, p) for i, p in hits) + ETA * sum(p == 8 for _, p in hits)
        record(4, 3, h)
    low = min(hit(i, p) for i, p in types)
    four = min(hit(4, p) for p in range(3))
    for s in range(5, 11):
        for r in range(3, s):
            leaf = THREE * 3 * ETA if (s, r) == (10, 3) else 0
            record(s, r, r * low - F(UNIT, s))
            record(s, r, r * four - F(UNIT, s) - TWO * (r - 2) * top(T, s) - leaf)
            if leaf:
                record(s, r, four + 2 * low - F(UNIT, s) - leaf)
    return count, least


def cover(test, a, b, depth=0):
    if test(a, b):
        return 1
    assert depth < 25, (a, b)
    mid = (a + b) / 2
    return cover(test, a, mid, depth + 1) + cover(test, mid, b, depth + 1)


def g(i, x, j=10):
    return 1 / (i + x) ** 2 - 1 / (j + x) ** 2


def supply(k, s, e, a, b):
    d = F(10, k)
    c = b + d
    slope = (1 - F((s - 3) * (10 - s), s) / (s + a)) / 30
    slope += (F(2 - e) / (10 + c) + F(e) / (s - 1 + c) - 1 / (s + a)) / 15
    assert slope > 0
    return F(k - 1, k) * (slope + F((FLAG if e else PLAIN)[s], UNIT) / c) / L(c) - F(2 * e, k) * g(2, a - 2 * d)


def balance(k, pad, low, high):
    """Supply exceeds demand for low <= u <= high at rank k. pad = size of the added cliques, 0 for none."""
    d = F(10, k)

    def G(b, x):
        if not pad:
            return F(9, 4) * g(2, x)
        return max(F(9, 4) * g(2, x), max(b - pad, 0) * g(pad, x), (pad - 1) * g(2, x, max(2, pad)))

    count = 0
    for s, e in product(range(3, 11), (0, 1)):
        def test(a, b):
            demand = (s - 1) * G(9, a) + b * G(10, a - 2 * d) + e * max(8 + b, 2 * b) * G(9, a - d)
            return supply(k, s, e, a, b) > F(k + 1, k * k) * demand
        count += cover(test, low, high)
    return count


def order(pad, n, starts):
    """Ranks k with 20k-10 > n, for all orders from n to 20k-11 (Section 5). Each stage uses its first rank."""
    assert 20 * starts[0] - 30 <= n and starts[0] >= 99
    least = F(1) if pad == 1 else F(10, 9)  # excluded vertices for each element of K
    count = 0
    for k, after in zip(starts, starts[1:] + [None]):
        if after is None:
            low, high = F(0), 20 - least
        else:
            last = after - 1
            low = max(F(0), F(n - 10 * (last + 1), last)) if pad else F(0)  # part (a) has no condition on n
            high = F(20 * last - 11, last) - least * F(last + 1, last)
        assert low < high
        count += balance(k, pad, low, high)
    return count


def balance5(k):
    """The same with all closed degrees at least five."""
    d = F(10, k)

    def h(x):
        return g(5, max(x, F(0)))

    count = 0
    for s in range(5, 11):
        for e in range(1 + (s > 5)):
            def test(a, b):
                c = b + d
                gain = 1 / ((5 + c) * (10 + c)) + (s - 5) / (c * (5 + c) * (s + c)) + e * (11 - s) / (c * (s - 1 + c) * (10 + c))
                need = F(5 * (k + 1), 4 * k * k) * ((s - 1) * h(a) + (b + e * (b / 2 + 8)) * h(a - 2 * d))
                return F(k - 1, k) * gain - F(2 * e, k) * h(a - 2 * d) > need + F(2, k) * h(a)
            count += cover(test, F(0), F(20))
    return count


def slots(left=39, low=2, used=()):
    if len(used) >= 4 and used[0] < used[-1] and sum(used) < 4 * used[-1]:
        yield used
    for i in range(low, min(left, 10) + 1):
        yield from slots(left - i, i, used + (i,))


def rank_three():
    total = hard = 0
    for p in slots():
        total += 1
        b = [1, 0, 0, 0, 0]
        for x in p:
            for j in range(4, 0, -1):
                b[j] += x * b[j - 1]
        D, M, n = p[-1], p[-2], sum(p)

        def f(i, t):  # 3*b[3] times the bound f(i,t) of Section 2
            return (n - 2 * D - i + 2 * max(0, n - D - i + t)) * b[3] - 4 * b[4]
        if f(D, 1) > 0:
            continue
        hard += 1
        assert M < D and f(M, 1) > 0
        assert max(-t * f(D, t) for t in range(D)) < 4 * (D - M) ** 2 * b[3]
    return total, hard


# size of the clique components (0 for none): sufficient order, first ranks of the stages
ORDER = {0: (1950, [99, 174]), 1: (11119, [557, 893, 1055, 1082, 1088, 1090, 1091, 1092, 1093]),
         2: (6150, [309]), 3: (4350, [219]), 4: (2950, [149]), 5: (2030, [103, 125, 162]),
         6: (2750, [139, 152, 178, 258]), 7: (3730, [188, 212, 275]), 8: (4930, [248, 315]),
         9: (6210, [312, 588]), 10: (7570, [380])}

if __name__ == "__main__":
    assert __debug__
    print("thinning cases", thinning())
    print("local cases, least reserve", *account())
    total = 0
    for pad, (n, starts) in ORDER.items():
        count = order(pad, n, starts)
        total += count
        print("cliques of size", pad, "order", n, "stages", len(starts), "intervals", count)
    print("intervals", total)
    print("order", 1 + sum(n - 1 for pad, (n, _) in ORDER.items() if pad))
    print("closed degrees 5-10, rank 22 intervals", balance5(22))
    print("rank three: lists, with missing pairs", *rank_three())
