#!/usr/bin/env python3
"""Check exact schedules and double counting identities in the article."""
from fractions import Fraction as Q
from itertools import combinations
from math import comb


def valid(r, s, initial, xs):
    if not (0 < xs[0] < initial and all(0 < x < 1 for x in xs)):
        return False
    for a, b in zip(xs, xs[1:]):
        s += r * b
        if not (a < b and s < a):
            return False
    return (1 + r) * (1 - xs[-1]) < 1 - s


def margin(r):
    return 1 - r - r**2 - 8*r**3


def scales():
    x = tuple(Q(t, 1000) for t in (62, 184, 360, 530))
    for r in [Q(1, 3), Q(167, 500)]:
        assert valid(r, 0, Q(1, 16), x)
        assert valid(r, Q(1, 16), Q(3, 16), x[1:])
    assert margin(Q(3869, 10000)) > 0 > margin(Q(387, 1000))
    for r in [Q(3869, 10000), Q(38691, 100000)]:
        a = Q(1, 8)
        b, c = a/r, (1-r)*a/r**2
        assert r*b == a and r*(b+c) == b
        assert (1+r)*c-b-r == margin(r)/(8*r**2)
        e = margin(r)/128
        a -= e
        b = (a-e)/r
        c = (b-r*b-e)/r
        assert valid(r, 0, Q(1, 8), (a, b, c))
    assert not valid(Q(1, 3), 0, Q(1, 16), (Q(1, 16), *x[1:]))
    assert not valid(Q(1, 3), 0, Q(1, 16), (x[0], 3*x[0], *x[2:]))
    assert not valid(Q(1, 3), 0, Q(1, 16), (*x[:-1], Q(49, 100)))
    assert not valid(Q(35, 100), 0, Q(1, 16), x)
    print("PASS exact scales and 4 negative controls")


def bits(x):
    while x:
        b = x & -x
        yield b.bit_length() - 1
        x ^= b


def seed_count(n, edges, omit_diagonal=False):
    a = [0]*n
    for x, y in edges:
        a[x] |= 1 << y
        a[y] |= 1 << x
    # Count the left sides directly. Ordered pairs include both (a,b) and (b,a).
    s = t = 0
    for i, j in combinations(range(n), 2):
        y = a[i] & a[j]
        s += 2*y.bit_count()
        t += 2*sum((a[u] & y).bit_count() for u in bits(y))
    if not omit_diagonal:
        for y in a:
            s += y.bit_count()
            t += sum((a[u] & y).bit_count() for u in bits(y))
    # Count oriented triangles independently from triples, not from seed pairs.
    tri = 6 * sum(1 for i,j,k in combinations(range(n),3)
                  if a[i]>>j & 1 and a[j]>>k & 1 and a[i]>>k & 1)
    co = [(a[i] & a[j]).bit_count() for i,j in edges]
    d = max([v.bit_count() for v in a], default=0)
    return (s == sum(y.bit_count()**2 for y in a) <= n*d*d and
            tri == 2*sum(co) and t == 2*sum(k*k for k in co) and
            n*d*t >= tri**2)


def main():
    if not __debug__:
        raise RuntimeError("Run without -O.")
    scales()
    count = 0
    for n in range(7):
        e = list(combinations(range(n),2))
        for mask in range(1 << len(e)):
            assert seed_count(n, [e[i] for i in bits(mask)])
            count += 1
    assert count == sum(1 << comb(n,2) for n in range(7))
    assert not seed_count(3, list(combinations(range(3),2)), omit_diagonal=True)
    print("PASS both seed identities and Cauchy bound on", count, "labelled graphs")
    print("PASS omission of diagonal rejected")


if __name__ == "__main__":
    main()
