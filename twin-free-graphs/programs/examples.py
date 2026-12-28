"""Enumerate the six examples by maximal cliques of the complement. Python 3."""
from itertools import product


def counts(vertices, adjacent):
    n = len(vertices)
    graph = [{j for j, y in enumerate(vertices) if i != j and adjacent(x, y)}
             for i, x in enumerate(vertices)]
    assert len(set(map(frozenset, graph))) == n, "twins"
    assert all(i in graph[j] for i, row in enumerate(graph) for j in row)
    universe = set(range(n))
    compat = [universe - row - {i} for i, row in enumerate(graph)]

    def extend(chosen, possible, excluded):
        if not possible and not excluded:
            yield frozenset(chosen)
            return
        while possible:
            v = possible.pop()
            yield from extend(chosen | {v}, possible & compat[v], excluded & compat[v])
            excluded.add(v)

    found = list(extend(set(), universe.copy(), set()))
    assert len(set(found)) == len(found)
    for m in found:
        assert all(m.isdisjoint(graph[i]) for i in m)
        assert all(not m.isdisjoint(graph[i]) for i in universe - m)
    return n, len(found), n - max(map(len, found))


def join(parts):
    vs = list(product(range(parts), range(-4, 16)))

    def adjacent(v, w):
        (i, x), (j, y) = v, w
        a, b = sorted((x, y))
        return i != j or (a < 0 and (b < 0 or bool(b & (1 << (-a-1)))))

    return counts(vs, adjacent)


def colours():
    vs = [(0, x) for x in product(range(1, 4), repeat=2)]
    vs += list(product((1, 2), (1, 2)))

    def adjacent(v, w):
        (i, x), (j, y) = sorted((v, w))
        return i != j and (i != 0 or x[j-1] <= y)

    return counts(vs, adjacent)


def trees():
    # Upward transitive closure, omitting the second root.
    succ = {"L1": {"x1", "L2"}, "L2": {"x2", "L3"},
            "L3": {"x3", "L4"}, "L4": {"x4", "x5"},
            "x1": {"R2"}, "x2": {"R2"}, "x3": {"R3"},
            "x4": {"R4"}, "x5": set(), "R2": {"R3"},
            "R3": {"R4"}, "R4": set()}
    for v in succ:
        for u in succ:
            if v in succ[u]:
                succ[u].update(succ[v])
    return counts(list(succ), lambda x, y: y not in succ[x] and x not in succ[y])


def boxes():
    vs = [(-a, b, -c, d) for a, b, c, d in product((0, 1), repeat=4)]
    vs += [(t, t, 0, 0) for t in (-1, 1)] + [(0, 0, t, t) for t in (-1, 1)]
    return counts(vs, lambda x, y: any(x[i+1] < y[i] or y[i+1] < x[i]
                                       for i in (0, 2)))


def stars():
    def adjacent(v, w):
        (a, b), (c, d) = v, w
        return (a == c and min(b, d) == 0) or (b == d and min(a, c) == 0)

    return counts(list(product(range(4), repeat=2)), adjacent)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    rows = [join(2), join(3), colours(), trees(), boxes(), stars()]
    for row in rows:
        print(*row)
    assert rows == [(40, 10, 24), (60, 15, 44), (13, 5, 4),
                    (12, 5, 6), (20, 5, 4), (16, 50, 6)]
