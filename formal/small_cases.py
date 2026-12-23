#!/usr/bin/env python3
"""Independent finite regression tests for the assigned ordering lemma."""
from functools import lru_cache
from itertools import combinations, permutations, product


def bits(mask):
    while mask:
        bit = mask & -mask
        yield bit.bit_length() - 1
        mask ^= bit


def nonempty_subsets(mask):
    sub = mask
    while sub:
        yield sub
        sub = (sub - 1) & mask


def graph(n, edges):
    adj = [0] * n
    for v, w in edges:
        adj[v] |= 1 << w
        adj[w] |= 1 << v
    return adj


def potential(adj, S, U):
    twice = sum((S & adj[v]).bit_count() for v in bits(S))
    assert twice % 2 == 0
    return 3 * S.bit_count() + (U & S).bit_count() - 3 * (twice // 2)


def accepts(adj, S, U, order):
    seen = 0
    colour_sets = [0, 0, 0]
    for v, c in order:
        bit = 1 << v
        if seen & bit or not S & bit or c not in (0, 1, 2):
            return False
        if c == 0 and not U & bit:
            return False
        if colour_sets[c] & adj[v]:
            return False
        if (adj[v] & seen).bit_count() > (3 if c == 0 else 1):
            return False
        seen |= bit
        colour_sets[c] |= bit
    return seen == S


def exercise(adj):
    n = len(adj)
    whole = (1 << n) - 1
    counts = [0, 0, 0, 0]

    @lru_cache(None)
    def good(S, U):
        return all(potential(adj, T, U) > 0 for T in nonempty_subsets(S))

    @lru_cache(None)
    def extend(S, U):
        if not S:
            return ()
        for v in bits(S):
            base = S ^ (1 << v)
            if (adj[v] & S).bit_count() <= 1:
                order = extend(base, U & base)
                colour = 2 if any((1 << x) & adj[v] and c == 1 for x, c in order) else 1
                return order + ((v, colour),)
            if (U >> v) & 1 and (adj[v] & S).bit_count() <= 3:
                new = U & base & ~adj[v]
                if good(base, new):
                    return extend(base, new) + ((v, 0),)
        raise AssertionError("no removable vertex")

    for U in range(whole + 1):
        counts[0] += 1
        if not good(whole, U):
            continue
        counts[1] += 1
        assert accepts(adj, whole, U, extend(whole, U))
        incoming = [0] * n
        for v in bits(U):
            if adj[v].bit_count() not in (2, 3):
                continue
            base = whole ^ (1 << v)
            new = U & base & ~adj[v]
            for T in nonempty_subsets(base):
                if potential(adj, T, new) > 0:
                    continue
                counts[2] += 1
                assert potential(adj, T, U) == 1
                assert (adj[v] & T).bit_count() == 1
                assert adj[v] & T & U
                w = next(bits(adj[v] & T))
                incoming[w] |= 1 << v
        for w, I in enumerate(incoming):
            if I:
                counts[3] += 1
                assert I & ~adj[w] == 0 and U >> w & 1
                assert I.bit_count() + 2 <= adj[w].bit_count()
    return counts


def controls():
    tri = graph(3, combinations(range(3), 2))
    assert min(potential(tri, T, 0) for T in nonempty_subsets(7)) == 0
    assert not any(accepts(tri, 7, 0, zip(p, c))
                   for p in permutations(range(3)) for c in product(range(3), repeat=3))
    extra = graph(4, combinations(range(3), 2))
    assert potential(extra, 15, 0) == 3 and potential(extra, 7, 0) == 0
    good = ((0, 1), (1, 2), (2, 0))
    assert accepts(tri, 7, 7, good)
    bad = [
        (tri, 7, 3, good),                            # restricted colour zero
        (tri, 7, 7, ((0, 1), (1, 1), (2, 0))),       # colour collision
        (tri, 7, 7, ((0, 0), (1, 1), (2, 2))),       # two predecessors in colour two
        (tri, 7, 7, ((0, 1), (1, 2), (1, 0))),       # repeated vertex
        (tri, 7, 7, good[:2]),                       # missing vertex
        (graph(5, [(0, i) for i in range(1, 5)]), 31, 31,
         ((1, 1), (2, 1), (3, 1), (4, 1), (0, 0))), # four predecessors in colour zero
    ]
    for args in bad:
        assert not accepts(*args)
    assert len(bad) == 6


def main():
    if not __debug__:
        raise RuntimeError("run without -O")
    controls()
    totals = [0, 0, 0, 0]
    for n in range(6):
        E = list(combinations(range(n), 2))
        for mask in range(1 << len(E)):
            row = exercise(graph(n, [E[i] for i in bits(mask)]))
            totals = [a + b for a, b in zip(totals, row)]
    assert totals == [33867, 20141, 120, 120]
    print("assignments, positive, failed witnesses, target tests", *totals)
    print("PASS 6 invalid certificates and 2 potential controls")


if __name__ == "__main__":
    main()
