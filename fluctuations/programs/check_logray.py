"""Independent exact tests for LogRay. Run with python3 -I -B check_logray.py."""
from fractions import Fraction as Q
from itertools import combinations, product
from math import lcm, prod


def check(n, edges, x):
    adj = [set() for _ in x]
    for i, j in edges:
        adj[i].add(j)
        adj[j].add(i)
    active = {i for i in range(n) if x[i]}
    # A connected nonclique has an induced P3 on a shortest path.
    flat = all(j in adj[i] for v in active
               for i, j in combinations(adj[v] & active, 2))
    s = [w + sum(x[j] for j in adj[i]) for i, w in enumerate(x)]
    c = {i: x[i] / s[i] for i in active}
    d = lcm(*(w.denominator for w in c.values()))
    sets = [I for k in range(n + 1) for I in combinations(range(n), k)
            if all(i not in I or j not in I for i, j in edges)]
    coeff = [Q(0)] * (n + 1)
    for I in sets:
        coeff[len(I)] += prod(x[i] for i in I)
    values = []
    for t in (Q(1, 3), Q(1), Q(3)):
        # Evaluate Z(t exp(h)) modulo h^3 by Horner multiplication.
        a = b = e = Q(0)
        for z in reversed(coeff):
            a, b, e = z + t*a, t*(b+a), t*(e+b+a/2)
        slope = b/a
        curvature = 2*e/a - (b/a)**2
        value = a**d  # exp(d Lambda), no approximate logs
        for i, w in c.items():
            r = t*s[i]
            p = r/(1+r)
            slope -= w*p
            curvature -= w*(p-p*p)
            value /= (1+r)**int(d*w)
        # Recompute directly from normalized probabilities and squared deviations.
        weights = [prod((t*x[i] for i in I), start=Q(1)) for I in sets]
        assert a == sum(weights)
        mean = sum(len(I)*w for I, w in zip(sets, weights))/a
        var = sum((len(I)-mean)**2*w for I, w in zip(sets, weights))/a
        assert slope == mean - sum(t*w/(1+t*r) for w, r in zip(x, s))
        assert curvature == var - sum(t*w/(1+t*r)**2 for w, r in zip(x, s))
        assert all(y == 0 if flat else y > 0 for y in (slope, curvature, value-1))
        values.append(value)
    delta = values[0]*values[2] - values[1]**2
    assert delta == 0 if flat else delta > 0
    return flat


if __name__ == '__main__':
    assert __debug__
    counts = [0, 0]
    for n in range(5):
        pairs = list(combinations(range(n), 2))
        for mask in range(1 << len(pairs)):
            edges = [p for k, p in enumerate(pairs) if mask >> k & 1]
            for x in product((Q(0), Q(1, 2), Q(2)), repeat=n):
                counts[check(n, edges, x)] += 1
    print(f'{sum(counts)} cases, {counts[0]} strict, {counts[1]} flat, '
          f'{3*sum(counts)} derivative pairs')
