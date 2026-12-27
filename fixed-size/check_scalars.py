#!/usr/bin/env python3
"""Exact rational check of the scalar inequalities in Section 5. Standard library only.

This checks the last lemma of that section, which is also verified in Lean. The parameter c runs
over [0,3.2) in 320 half-open intervals. A positive reciprocal is bounded at the right end of its
interval and a subtracted reciprocal at the left end. Prices are constant on
each interval.
"""
from fractions import Fraction as Q
from itertools import combinations_with_replacement as pairs

STEPS = [(15, 150), (40, 135), (69, 115), (101, 95), (156, 70), (210, 50), (310, 30)]
RESERVE = Q(1, 10000)


def price(j):
    """The price on [j/100,(j+1)/100), extended constantly to j<0."""
    return next((Q(m, 1000) for end, m in STEPS if j < end), Q(0))


def main():
    best, count = {}, 0

    def check(label, margin, case):
        nonlocal count
        count += 1
        assert margin >= RESERVE, (label, margin, case)
        best[label] = min(best.get(label, (Q(10**6), ())), (margin, case))

    for j in range(320):
        lo, hi = Q(j, 100), Q(j + 1, 100)
        now, before = price(j), price(j - 10)
        gain = {x: 1 / (hi + x) for x in range(2, 10)}
        direct = {x: now / (x - 2) if x >= 5 else Q(0) for x in gain}
        worst = min(gain[x] - direct[x] for x in gain)
        for s in range(3, 10):
            loss = 1 / (lo + s)
            for p in range(3, s):
                check("three or more hits", (p * worst - loss) / (p - 1), (j, s, p))
            private = {3: before / (s - 1), 4: 2 * before / (s - 2)} if s >= 5 else {}
            for a, b in pairs(range(2, 10), 2):
                h, case = gain[a] + gain[b] - loss, (j, s, a, b)
                if s <= 4 and a >= 5:
                    check("primary mark", h + now * (Q(1, 2 ** (s - 3))
                          - Q(1, a + 2 - s) - Q(1, b + 2 - s)), case)
                elif s == 5 and a >= 8:
                    check("auxiliary mark", h + now * (Q(1, 4) - Q(1, a - 2) - Q(1, b - 2)), case)
                    check("one active hit", h - max(direct[a], direct[b]), case)
                else:
                    cost = sum(direct[x] + private.get(x, 0) for x in (a, b))
                    if a >= 3 and ((b <= 4 and s >= 5) or (b <= 5 and s >= 8)):
                        check("circuit", h - cost - max(before / 2, Q(27, 2) / 600), case)
                    else:
                        check("other pair", h - cost, case)

    # 3.2 <= c <= 36 and k >= 600. Only circuit payments of at most 13.5/k remain.
    check("large c, two hits", Q(1, 5) / (45 * 39), ())
    check("large c, further hit", Q(1, 45), ())
    check("large c, circuit", Q(1, 41) - Q(27, 2) / 600, ())
    print("checks", count)
    for label, (margin, case) in best.items():
        print(f"{label}: at least {margin} at {case}")


if __name__ == "__main__":
    main()
