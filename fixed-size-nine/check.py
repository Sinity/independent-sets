"""Finite part of the proof. Standard library only, no price search required.
Prices in 1/100000. Unlisted prices are zero. No floating point arithmetic.
"""

from fractions import Fraction as F
from itertools import combinations_with_replacement as multisets, product
from math import isqrt
from collections import Counter

Q = {
    4: [1875],
    5: [8333, 4688],
    6: [11979, 7206, 1838, 1225],
    7: [14357, 11769, 9156, 6477, 3538],
    8: [16190, 12923, 9546, 5926, 3624],
    9: [18992, 13579, 9393, 4946, 1116],
    10: [21429, 14274, 9711, 4958, 2077],
}
T = {
    8: [893, 728, 452],
    9: [2532, 2078, 1688, 1038, 160],
    10: [3750, 3128, 2730, 2135, 1710, 1270, 1429, 1905],
}
R = {
    4: [1250],
    5: [3125],
    6: [4179, 613],
    7: [2549, 966],
    8: [3102, 1354, 162],
    9: [3797, 2253, 740],
    10: [4158, 2955, 1238, 134],
}
SCALE = 100000
LEAF = 1200
EPS = 110
H = {3: 4, 4: 6, 5: 7, 6: 7}
D = range(2, 11)


def get(table, x, i):
    a = table.get(x, ())
    return a[i] if 0 <= i < len(a) else 0


def mx(table, x):
    return max(table.get(x, [0]))


def ok(j, x):
    return j in H and x >= H[j]


def price(x, p):
    return F(get(Q, x, p) + get(T, x, p), x - 1 - p)


def rho(x, j):
    return get(R, x, j - 3)


def f(x):
    return F(SCALE, x)


def weight(j, u, v):
    # Counts of extra neighbors private to distinct endpoints are disjoint.
    assert 0 <= u and 0 <= v and u + v <= j - 3
    if (j, u, v) == (5, 0, 0):
        return F(27, 100)
    return min(
        F(1, 2 ** (j - 3 - u - v)),
        F(isqrt(1000000 // ((j - 2 - u) * (j - 2 - v))), 1000),
    )


def check():
    if not __debug__:
        raise RuntimeError("Enable assertions for the certificate")
    for table in (Q, T, R):
        for x, row in table.items():
            assert x in D and 0 < len(row) <= x - 1 and min(row) >= 0
            if table is R:
                assert all(ok(j, x) for j, a in enumerate(row, 3) if a)
    assert max(map(max, Q.values())) <= 22000 and max(map(max, T.values())) <= 4000
    assert max(map(max, R.values())) <= 5000
    # Extra choices eliminated by private neighbors and ineligible conflicts.
    cnt = Counter()
    for j in H:
        for u, v, k in product(range(j - 2), repeat=3):
            if u + v + k > j - 3:
                continue
            w = weight(j, u, v)
            # Ordinary thinning, or a full 5 with 2 conflicts. For the latter
            # marginals are 1/2 as center, 1/4 otherwise. Probability >=1/10.
            if (j, k) == (5, 2):
                assert w <= F(1, 4) + F(1, 40)
                assert H[j] > max(H)
                # Both other neighbors are ineligible, so decoding weight is one.
                assert F(1, 2) ** 2 <= 1 and 2 * F(1, 4) ** 2 <= 1
            else:
                assert w <= F(1, 2**k)
                assert w * w * (j - 2 - u) * (j - 2 - v) <= 1
                if k:  # If touched by a correlated coin, one conflict is a 5.
                    assert H[j] > 5
                    assert 2 * w * w * (j - 3 - u) * (j - 3 - v) <= 1, (j, u, v, k, w)
            cnt["thinning"] += 1
    worst = {}

    def test(name, residual, case, r=2):
        m = residual / (r - 1)
        if name not in worst or m < worst[name][0]:
            worst[name] = (m, case)
        cnt[name] += 1
        assert m >= EPS, (name, m, case)

    # Check every unordered pair of hit degrees and all possible private counts.
    types = [(x, p) for x in D for p in range(x - 1)]
    for s in range(3, 11):
        for (x, p), (y, r) in multisets(types, 2):
            h = f(x) + f(y) - f(s) - price(x, p) - price(y, r)
            for j in (x, y):
                h -= (j - 2) * rho(s, j)
            if ok(x, s) and ok(y, s):
                h -= F(mx(Q, s), 2)
            case = (s, x, p, y, r)
            if not (ok(s, x) and ok(s, y)):
                test("plain", h, case)
                continue
            q = min(get(Q, x, p), get(Q, y, r))
            for u in range(min(s - 3, p) + 1):
                for v in range(min(s - 3 - u, r) + 1):
                    a = h + (p - u) * rho(x, s) + (r - v) * rho(y, s)
                    test("pair", a + q * weight(s, u, v), case + (u, v))
                    if s == 4 and not u + v:
                        test("displaced", a + q - LEAF, case)
    # A full 4 with three high hits. Each eight-private hit earns the leaf bonus.
    for hits in multisets([(x, p) for x, p in types if x >= 6], 3):
        h = sum(f(x) - price(x, p) + LEAF * (p == 8) for x, p in hits) - f(4)
        test("triple", h + min(get(T, x, p) for x, p in hits), hits, 3)
    # Other r-hit vertices pay at most A_x per hit. For s>=5 the minimum
    # untreated value is bounded by the least single contribution times r.
    best = {x: min(f(x) - price(x, p) for p in range(x - 1)) for x in D}
    for hits in multisets(D, 3):
        if hits[0] < 6:
            test("low triple", sum(best[x] for x in hits) - f(4), hits, 3)
    for s in range(5, 11):
        for r in range(3, s):
            test("ordinary", r * min(best.values()) - f(s), (s, r), r)
            test(
                "triple output",
                r * best[4]
                - f(s)
                - (r - 2) * mx(T, s)
                - (3 * LEAF if (s, r) == (10, 3) else 0),
                (s, r),
                r,
            )
    # A leaf switch may have other hit degrees. At least one of the three is 4.
    test(
        "leaf output",
        best[4] + 2 * min(best.values()) - f(10) - 3 * LEAF - mx(T, 10),
        (10, 3),
        3,
    )
    for s in range(3, 11):
        assert 0 <= 2 * (s - 3) * (10 - s) <= s * s
    print("scalar checks", sum(cnt.values()))
    for name in sorted(cnt):
        w = worst.get(name)
        print(name, cnt[name], "" if not w else (w[0] / SCALE, w[1]))


if __name__ == "__main__":
    check()
