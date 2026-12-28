"""Two closed degrees a < b <= 10 with b > 2a. Exact arithmetic, standard library only.

Checks the weight conditions and the tests of Section 7 for all benchmark sizes
N < N0(a,b), the closed bounds that cover N >= N0(a,b), and the label inequality
for a = 4. Ranks k >= 4, since smaller ranks are covered in Section 2.
"""
from fractions import Fraction as F
from itertools import product
from math import comb, lcm
from multiprocessing import Pool

PAIRS = [(2, b) for b in range(5, 11)] + [(3, b) for b in range(7, 11)] + [(4, 9), (4, 10)]


def weights(a, b, m, n, k):
    """High and low weights in units of 1/H. The defining conditions are asserted."""
    N, d = m + n, b - a
    lo, hi = max(0, k - m), min(n, k)

    def row(j, h):
        return comb(n, h) * comb(m, j - h) * b**h * a ** (j - h)

    def P(h):
        return b * (k - h) * (n - h)

    def Q(h):
        return a * h * (m - k + h)

    r = [row(k, h) for h in range(lo, hi + 1)]
    B, M = sum(r), sum(h * w for h, w in enumerate(r, lo))
    D = (k + 1) * sum(row(k + 1, h) for h in range(max(0, k + 1 - m), min(n, k + 1) + 1))
    assert B > 0 and D == (a * m + b * n - a * k) * B - d * M
    g = [(d * (M - h * B), B * (P(h) - Q(h))) for h in range(lo)]
    part = 0
    for h in range(lo, hi):
        part += (M - h * B) * r[h - lo]
        g.append((d * part, B * P(h) * r[h - lo]))
    u, v = g[-1]
    g.extend((u * (a * (N - 1) + d * (h - hi + 1)), v * a * (N - 1)) for h in range(hi, k))
    assert len(g) == k and all(u > 0 and v > 0 for u, v in g)
    H = 3 * b * lcm(*(v for _, v in g))
    G = [u * (H // v) for u, v in g]
    U = [H - (k - h) * z for h, z in enumerate(G)] + [H]
    V = [H] + [H + (h + 1) * z for h, z in enumerate(G)]
    for j in range(k + 1):
        if b * U[j] < a * V[j]:
            U[j:] = [a * V[j] // b] * (k - j + 1)
            V[j:] = [V[j]] * (k - j + 1)
            break
    for h in range(k + 1):
        assert 0 < U[h] <= H <= V[h] and a * V[h] <= b * U[h]
        assert B * (b * (n - h) * U[h] + a * (m - k + h) * V[h]) >= D * H
        assert h * U[h - 1] + (k + 1 - h) * V[h] <= (k + 1) * H
    return H, U, V


def share(a, b):
    """Units per high incidence and the cap per private low alternative."""
    d = b - a
    if a == 2:
        cap = F(4, 3)
        return max(z * max(d - cap * (z - 1), 0) / (b - 1 - z) for z in range(1, b - 1)), cap
    cap = F(5, 4)
    # z private lows. Any d eligible neighbors if z < d. Otherwise first the eligible
    # private lows, z-2 or z-1 of them, up to the cap, then the rest equally.
    worst = F(d - 1)
    for z in range(d, b):
        for own in (z - 2, z - 1):
            rest = max(d - cap * own, 0)
            if rest:
                others = d - own
                assert others > 0 and rest / others <= 1
                worst = max(worst, z * rest / others)
    assert worst == d - 1
    return worst, cap


def tests(a, b, m, n, k):
    H, U, V = weights(a, b, m, n, k)
    t, d, J = k - 1, b - a, a * m + b * n - b
    c = [0] + [max(0, V[h] - U[h] - V[h - 1] + U[h - 1]) for h in range(1, k + 1)] + [0] * 3
    if a < 4:
        r, cap = share(a, b)
        e = [max(0, V[h] - 2 * U[h]) if a == 3 and h >= 2 else 0 for h in range(k + 1)] + [0] * 3
        unit = r.denominator * 12 * d * t
        top = 0
        for h in range(k, -1, -1):
            top = max(top, e[h + 2])
            D = int(unit * r) // d * c[h] + unit // d * e[h]
            q = unit // (d * t)
            M = q * (J * max(c[h], c[h + 1]) + (b - 2) * (t - 1) * c[h + 1]) + unit // d * e[h + 1]
            L = int(q * cap) * (J * max(c[h + 1], c[h + 2]) + (a - 2) * (t - 1) * c[h + 2]) + unit // d * e[h + 2]
            Z = unit // (2 * d) * (b - 1) * top
            u, v = unit * U[h], unit * V[h]
            out = [unit * H]
            if h >= 3:
                out.append(2 * u - 3 * D)
            if h and k - h:
                out += [u - D, v - D - M]
            if k - h >= 2:
                out.append(2 * v - u - 2 * L - Z)
            yield h, min(out), unit * H
        return
    # a = 4. Triple price A, label rates 2A/3 and R.
    A = [max(F(2 * (v - 2 * u), b - 6), z * COVER[b]) for u, v, z in zip(U, V, c)] + [F(0)] * 3
    top = F(0)
    for h in range(k, -1, -1):
        top = max(top, A[h + 2])
        u, v = U[h], V[h]
        D = A[h] + F((b - 2) * c[h], d)
        M = F(J * max(c[h], c[h + 1]), d * t) + F(4, 3) * A[h + 1] + F((b - 2) * c[h + 1], d)
        R = rate(b, A[h + 2], c[h + 2])
        L = F(J * max(c[h + 1], c[h + 2]), d * t) + 2 * R
        out = [F(H)]
        if h >= 2:
            out.append(u - 2 * A[h])
        if h >= 3:
            out += [2 * u - 3 * D, 3 * u - v - 2 * A[h]]
        if h and k - h:
            out += [u - D, v - D - M]
        if k - h >= 2:
            out.append(2 * v - u - 2 * L - (b - 2) * top / 2)
        if h >= 2 and k - h:
            out.append(u + v - 2 * D - F((b - 2) * c[h + 1], d))
        if h and k - h >= 2:
            out.append(2 * v - D - 2 * F((b - 2) * c[h + 2], d))
        if k - h >= 3:
            out.append(3 * v - u - 3 * F((b - 2) * c[h + 3], d) - max(A))
        out.append(F(H) - max(A))
        yield h, min(out), H


COVER = {9: F(3, 4), 10: F(2, 3)}
SLOPE = {9: (F(1, 3), F(18, 25)), 10: (F(1, 4), F(71, 100))}


def rate(b, A, c):
    x, y = SLOPE[b]
    return max(2 * A / 3, (A + c) / 2, x * A + y * c)


def local(b):
    """The pair inequality for a = 4 in units A = 1, at the breakpoints of R."""
    count, worst, d = 0, F(9), b - 4
    x, y = SLOPE[b]
    for c in (F(0), F(1, 3), (F(1, 2) - x) / (y - F(1, 2)), 1 / COVER[b]):
        R = rate(b, F(1), c)
        types = []
        for p in range(b - 1):
            for z in range(p + 1):
                for wide in (False, True):
                    if (wide and p < 3) or (not wide and p > 3):
                        continue
                    q = b - 2 - p - (0 if wide else z * c)
                    assert q >= 0
                    types.append((p, z, wide, q, 1 + (z * c / d if wide else 0)))
        for (p, z, wide, q, C), (P, y, _, s, K) in product(types, repeat=2):
            for j, w in (("none", F(1, 2)), ("high", F(707, 1000)), ("low", F(1))):
                if j == "high" and p == z or j == "low" and (not z or (p == 3 and not wide)):
                    continue
                got = (z + y - (j == "low")) * R + F(2 * (p + P - z - y - (j == "high")), 3)
                worst = min(worst, got + w * min(q, s) - F(b - 6, 2) - C - K)
                count += 1
    assert worst >= 0
    return count, worst


def large(a, b, N):
    """The closed bounds of Section 7. Each holds for all larger N as well."""
    d, x = b - a, F(b - a, a)
    if N - 1 < x * (1 + 2 * x):
        return False
    g, j, p, U = x * x / (N + x), x * (1 + x) / (N + x), x * (1 + x) / N, F(a, b)
    if a == 2:
        D = share(a, b)[0] * g / d
        return 2 * U > 3 * D and 1 > D + j + g and 1 > F(8, 3) * j
    if a == 3:
        f = F(b - 6, b)
        return (1 > (d - 1) * g and 2 * F(b - 6, 3) < d
                and 1 - (2 + p) * f / d > (d + b - 3) * g / d + j
                and 1 > F(5, 2) * (j + g / d) + f * (b + 3) / (2 * d) * (1 + 2 * p))
    al, be = F(2 * (b - 8), b * (b - 6)), F(b - 8, 2 * (b - 6))
    q = (b - 2) * g / d
    return (COVER[b] * g <= al and 2 * be <= 1 and 3 - F(b, 4) >= 2 * be
            and (2 - 3 * be) * U >= 3 * q and 1 - al - F(4, 3) * al * (1 + p) >= j + 2 * q
            and 1 >= 2 * j + F(8, 3) * al * (1 + 2 * p) + F(72, 25) * g + (b - 2) * al * (F(1, 2) + p)
            and 2 >= 3 * q + be)


def cutoff(a, b):
    N = 5
    while not large(a, b, N):
        N += 1
    return N


def run(job):
    a, b, part, parts = job
    N0 = cutoff(a, b)
    best = (F(9), None)
    profiles = levels = 0
    todo = [(N - n, n, k) for N in range(5, N0) for n in range(1, N) for k in range(4, N)][part::parts]
    for m, n, k in todo:
        profiles += 1
        for h, u, v in tests(a, b, m, n, k):
            levels += 1
            assert u >= 0, (a, b, m, n, k, h)
            if u * best[0].denominator < best[0].numerator * v:
                best = (F(u) / v, (m, n, k, h))
    return a, b, N0, profiles, levels, best


if __name__ == "__main__":
    assert __debug__
    for b in (9, 10):
        print("local", b, *local(b), flush=True)
    parts = 4
    jobs = [(a, b, i, parts) for a, b in PAIRS for i in range(parts)]
    total = {}
    with Pool() as pool:
        for a, b, N0, p, l, w in pool.imap_unordered(run, jobs):
            q = total.setdefault((a, b, N0), [0, 0, (F(9), None)])
            q[0] += p; q[1] += l; q[2] = min(q[2], w, key=lambda x: x[0])
    for (a, b, N0), (p, l, (w, where)) in sorted(total.items()):
        print(f"({a},{b}) N<{N0} profiles {p} levels {l} least {w} at (m,n,k,h)={where}")
    print("total", sum(v[0] for v in total.values()), sum(v[1] for v in total.values()))
