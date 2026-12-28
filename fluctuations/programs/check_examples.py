"""Exact check of the numerical examples and a small test of each displayed inequality.

Every number printed in the paper's examples is recomputed in rational arithmetic
directly from the list of independent sets. Usage: python3 -I check_examples.py
"""
from fractions import Fraction as F
from itertools import combinations
import math
import random


class Model:
    """Hard-core model on vertices 0..n-1 with exact activities."""

    def __init__(self, n, edges, x):
        self.n, self.x = n, [F(v) for v in x]
        self.edges = [tuple(sorted(e)) for e in edges]
        self.nb = [set() for _ in range(n)]
        for u, v in self.edges:
            self.nb[u].add(v)
            self.nb[v].add(u)
        self.sets = {}
        for m in range(1 << n):
            I = [v for v in range(n) if m >> v & 1]
            if all(v not in self.nb[u] for u, v in combinations(I, 2)):
                w = F(1)
                for v in I:
                    w *= self.x[v]
                self.sets[frozenset(I)] = w
        self.Z = sum(self.sets.values())
        self.s = [self.x[v] + sum(self.x[u] for u in self.nb[v]) for v in range(n)]
        self.q = [1 / (1 + s) for s in self.s]
        self.p = [self.E(lambda I, v=v: v in I) for v in range(n)]
        self.a = [self.E(lambda I, v=v: not I & (self.nb[v] | {v})) for v in range(n)]

    def E(self, f):
        return sum(w * f(I) for I, w in self.sets.items()) / self.Z

    def var(self, f=lambda I: len(I)):
        m = self.E(f)
        return self.E(lambda I: (f(I) - m) ** 2)

    def B(self):
        return sum(x * q * q for x, q in zip(self.x, self.q))

    def linear(self):
        return sum(p * q for p, q in zip(self.p, self.q))

    def clique_instance(self):
        """No induced path on three vertices of positive activity."""
        pos = [v for v in range(self.n) if self.x[v]]
        return all(w in self.nb[u] for v in pos
                   for u, w in combinations([t for t in self.nb[v] if self.x[t]], 2))


def path(x):
    return Model(len(x), [(i, i + 1) for i in range(len(x) - 1)], x)


def examples():
    m = path([1, 1, 1])
    assert len(m.sets) == 5 and m.var() == F(2, 5) and m.B() == F(41, 144)
    assert 3 * F(1, (1 + 3) ** 2) == F(3, 16) and m.linear() == F(19, 60) > m.B()

    m = path([1, 2])
    wrong = sum(m.x[v] / (1 + (len(m.nb[v]) + 1) * m.x[v]) ** 2 for v in range(2))
    assert m.var() == m.B() == F(3, 16) and wrong == F(43, 225) > F(3, 16)

    m = path([1, 0, 2])
    assert m.var() == m.B() == F(17, 36) and m.clique_instance()

    m = path([1, 4, 2, 2])
    plus = Model(4, m.edges + [(0, 2)], m.x)
    assert m.var() == F(15, 44) and plus.var() == F(139, 400) > m.var()

    m = Model(6, [(0, 1)] + [(1, l) for l in (2, 3, 4)] + [(l, 5) for l in (2, 3, 4)],
              [100, 100, 2, 2, 2, 5])
    assert m.linear() == F(943517, 23620448) and m.B() == F(369731297, 9232759728)
    assert m.linear() < F(3995, 100000) < F(4004, 100000) < m.B() < m.var()
    assert sum(m.x) == 211

    m = Model(7, [(0, l) for l in range(1, 7)], [1] * 7)
    center = lambda I: 0 in I
    assert m.p[0] == F(1, 65) and m.var(center) == F(64, 4225)
    assert m.x[0] * m.q[0] ** 2 == F(1, 64) > m.var(center)
    # The blow-up of an integer activity by a clique, on a small case.
    m = path([2, 1, 3])
    lab = [0, 0, 1, 2, 2, 2]
    big = Model(6, [(u, v) for u, v in combinations(range(6), 2) if abs(lab[u] - lab[v]) <= 1], [1] * 6)
    assert (m.var(), m.B(), m.linear()) == (big.var(), big.B(), big.linear())
    return "examples: all equal to the printed values"


def statements(m, f):
    """Assert each displayed inequality on one instance. Returns whether it is a clique instance."""
    V, B, c = m.var(), m.B(), m.clique_instance()
    n = m.n
    assert (V == B) if c else (V > B)
    mean, mb = m.E(len), sum(x * q for x, q in zip(m.x, m.q))
    assert (mean == mb) if c else (mean > mb)
    lz = math.log(m.Z)
    lb = sum(float(m.x[v] / m.s[v]) * math.log1p(m.s[v]) for v in range(n) if m.x[v])
    assert lz >= lb - 1e-12 and (abs(lz - lb) < 1e-12 or not c)
    pair = lambda u, v: m.E(lambda I: not I & (m.nb[u] | m.nb[v] | {u, v}))
    assert V >= sum(x * a * a for x, a in zip(m.x, m.a)) + sum(
        m.x[u] * m.x[v] * pair(u, v) * (m.a[u] - m.a[v]) ** 2 for u, v in m.edges)
    assert m.var(lambda I: sum(f[v] for v in I)) >= sum(
        f[v] ** 2 * m.p[v] * m.q[v] for v in range(n))
    if all(m.x):
        size = max(map(len, m.sets))
        coeff = [sum(w for I, w in m.sets.items() if len(I) == k) for k in range(size + 1)]
        top = sum(x / s ** 2 for x, s in zip(m.x, m.s))
        ratio = coeff[-2] / coeff[-1]
        assert (ratio == top) if c else (ratio > top)
        # Comparison of squares, whenever the vacancies order the edges.
        kind = [{(m.a[v] > m.a[u]) - (m.a[v] < m.a[u]) for u in m.nb[v]} for v in range(n)]
        if m.edges and all(k in (set(), {1}, {-1}) for k in kind):
            assert sum(x * a * a for x, a in zip(m.x, m.a)) >= B
            return c, True
    return c, False


def sweep(trials=2500, seed=1):
    rng, cliques, ordered = random.Random(seed), 0, 0
    for _ in range(trials):
        n = rng.randint(1, 6)
        d = rng.choice([.2, .4, .6, .8])
        edges = [e for e in combinations(range(n), 2) if rng.random() < d]
        if rng.random() < .4:
            edges = [(u, v) for u, v in edges if (u + v) % 2]
        x = [rng.choice([0, F(1, 9), F(1, 2), 1, 1, 2, 7, 40]) for _ in range(n)]
        c, o = statements(Model(n, edges, x), [rng.randint(-4, 4) for _ in range(n)])
        cliques += c
        ordered += o
    return f"random instances: {trials}, clique instances {cliques}, ordered by vacancy {ordered}"


def top_sizes_all(n=5):
    """Equality for the two largest sizes on every labelled graph with n vertices."""
    pairs, unions = list(combinations(range(n), 2)), 0
    for m in range(1 << len(pairs)):
        nb = [1 << v for v in range(n)]
        for t, (u, v) in enumerate(pairs):
            if m >> t & 1:
                nb[u] |= 1 << v
                nb[v] |= 1 << u
        for x in ([1] * n, [1, 3, 2, 7, 5, 4][:n]):
            c = [0] * (n + 1)
            for S in range(1 << n):
                I = [v for v in range(n) if S >> v & 1]
                if all(nb[v] & S == 1 << v for v in I):
                    c[len(I)] += math.prod(x[v] for v in I)
            a = max(k for k in range(n + 1) if c[k])
            top = sum(F(x[v], sum(x[u] for u in range(n) if nb[v] >> u & 1) ** 2) for v in range(n))
            clique = all(nb[u] == nb[v] for u in range(n) for v in range(n) if nb[u] >> v & 1)
            assert (F(c[a - 1], c[a]) == top) if clique else (F(c[a - 1], c[a]) > top)
        unions += clique
    return f"two largest sizes: {1 << len(pairs)} labelled graphs on {n} vertices, {unions} unions of cliques"


def scalar(trials=100000, seed=2):
    """Floating-point test of the scalar lemma with the stated coefficients."""
    rng, worst = random.Random(seed), float("inf")
    for _ in range(trials):
        z = 1 + 10 ** rng.uniform(-4, 4)
        p = rng.choice([0, 1, rng.random()]) * (1 - 1 / z)
        R = 10 ** rng.uniform(-3, 3)
        h = 1 + math.log(z) - p / 2
        k, G = (.75, .2) if R < .5 else (11 / 16, 0.)
        tau = min(1, k * R)
        C, K = 2 * (1 - tau) / (1 + tau) ** 3, 4 * tau ** 2 / ((1 + tau) ** 3 * k * h)
        assert C * R + K * h <= 1 - (1 + R) ** -2 + 1e-12 and 2 * G <= C + 1e-15
        d = rng.random()
        y = (z / d - 1) * rng.choice([1, rng.random(), 10 ** rng.uniform(-6, 0)])
        if not (0 < d < 1 and y > 0):
            continue
        v, l = z / (1 + y), math.log1p(y)
        b, al, t = y * (1 - d) / z, y * d / z, (1 - d) / v
        rho = max(0, 1 - 1 / v - p)
        gap = C * b + K * l + G * al * rho - b * ((1 + t) ** -2 + d / (1 + t))
        worst = min(worst, gap / l)
    assert worst > -1e-10
    return f"scalar lemma: {trials} samples, least gap divided by l is {worst:.2e}"


if __name__ == "__main__":
    print(examples())
    print(sweep())
    print(top_sizes_all())
    print(scalar())
