#!/usr/bin/env python3
"""Independent exact checks of cosets, edge coefficients, and Boolean tables."""
import math
import random


def prime(p):
    return p > 1 and all(p % d for d in range(2, math.isqrt(p) + 1))


def factors(n):
    out = []
    for d in range(2, math.isqrt(n) + 1):
        if n % d == 0:
            out.append(d)
            while n % d == 0:
                n //= d
    if n > 1:
        out.append(n)
    return out


def primitive(p):
    fs = factors(p - 1)
    return next(x for x in range(2, p) if all(pow(x, (p - 1) // f, p) != 1 for f in fs))


def query_rows(p, a, n, rho):
    half = (p + 1) // 2
    # Positions use the low a bits as packing coordinates.
    if n <= a:
        return [([half] * n, {x: pow(half, n, p) for x in range(1 << n)})]
    pack = 1 << a
    tail = 1 << (n - a)
    length = (p - 1) // 2
    scale = pow(half, a, p)
    w = pow((1 - rho) % p, -1, p)
    gray = [i ^ (i >> 1) for i in range(tail)]
    q = []
    for block in range(tail // length):
        for i in range(block * length, block * length + length - 1):
            left, right = gray[i], gray[i + 1]
            changed = (left ^ right).bit_length() - 1
            v = [(left >> j) & 1 for j in range(n - a)]
            v[changed] = (1 - w) % p if v[changed] else w
            wanted = {left * pack + f: scale * (1 - w) % p for f in range(pack)}
            wanted.update({right * pack + f: scale * w % p for f in range(pack)})
            q.append(([half] * a + v, wanted))
    for left in gray[tail // length * length:]:
        v = [(left >> j) & 1 for j in range(n - a)]
        q.append(([half] * a + v, {left * pack + f: scale for f in range(pack)}))
    return q


def main():
    orbit_values = weights = tables = 0
    for a in range(3, 19):
        p = (1 << a) + 3
        if not prime(p):
            continue
        rho = primitive(p) ** 2 % p
        length = (p - 1) // 2
        orbit, v = set(), 1
        for _ in range(length):
            assert v not in orbit
            orbit.add(v)
            v = v * rho % p
        assert v == 1 and p - 2 in orbit and p - 1 not in orbit
        other = {-x % p for x in orbit}
        assert not orbit & other and len(orbit | other) == p - 1
        orbit_values += p - 1
        if a > 7:
            continue
        rng = random.Random(20261213 + p)
        for n in range(10):
            qs = query_rows(p, a, n, rho)
            assert len(qs) == ((1 << n) + p - 2) // (p - 1)
            for q, wanted in qs:
                for x in range(1 << n):
                    actual = math.prod(t if x >> i & 1 else 1 - t for i, t in enumerate(q)) % p
                    assert actual == wanted.get(x, 0)
                    weights += 1
            if n <= 4:
                masks = range(1 << (1 << n))
            else:
                masks = [0, 1, 1 << ((1 << n) - 1), (1 << (1 << n)) - 1]
                masks += [rng.getrandbits(1 << n) for _ in range(500)]
            wanted_rows = [w for _, w in qs]
            for z in masks:
                actual = any(sum(w for i, w in row.items() if z >> i & 1) % p != 0
                             for row in wanted_rows)
                assert actual == bool(z)
                tables += 1
    assert {-1 % 7, -2 % 7}.isdisjoint({x * x % 7 for x in range(1, 7)})
    print(f'{orbit_values} orbit residues, {weights} direct MLE weights, {tables} Boolean tables')


if __name__ == '__main__':
    main()
