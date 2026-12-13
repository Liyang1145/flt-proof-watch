#!/usr/bin/env python3
"""Independent exact audit of all sixteen-entry tables and of the dual orbit weights."""
from fractions import Fraction
from itertools import permutations, product
from math import prod

vertices = tuple(product((0, 1), repeat=4))
queries = tuple(product((0, 1, 2), repeat=4))


def cube_orbit(mask):
    active = [i for i in range(16) if mask >> i & 1]
    orbit = set()
    for p in permutations(range(4)):
        moved = [sum(((i >> j) & 1) << p[j] for j in range(4)) for i in active]
        for flip in range(16):
            orbit.add(sum(1 << (i ^ flip) for i in moved))
    return orbit


def main():
    qdata = []
    for q in queries:
        d = q.count(2)
        mask = 0
        for i, x in enumerate(vertices):
            coeff = prod(t if bit else 1 - t for t, bit in zip(q, x)) % 3
            same = all(t == 2 or t == bit for t, bit in zip(q, x))
            assert coeff == ((2**d) % 3 if same else 0)
            mask |= int(same) << i
        qdata.append((mask, (0, 16, 28, 39, 236)[d]))
    assert sum(t for _, t in qdata) == 1732
    minimum = min(sum(t for m, t in qdata if (m & f).bit_count() % 3) for f in range(1, 65536))
    assert minimum == 624
    hard = {}
    for representative, weight, expected in ((1, 78, 16), (7, 13, 96), (126, 19, 32), (28665, 15, 24)):
        orbit = cube_orbit(representative)
        assert len(orbit) == expected and not orbit.intersection(hard)
        hard.update(dict.fromkeys(orbit, weight))
    assert len(hard) == 168 and sum(hard.values()) == 3464 and 0 not in hard
    maximum = max(sum(w for f, w in hard.items() if (m & f).bit_count() % 3) for m, _ in qdata)
    assert maximum == 1248
    assert Fraction(minimum, 1732) == Fraction(maximum, 3464) == Fraction(156, 433)
    assert Fraction(1 - Fraction(156, 433), 2 - Fraction(156, 433)) == Fraction(277, 710)
    print("1,296 tensor coefficients; 5,308,335 nonzero-table/query pairs; 13,608 dual pairs")
    print(f"{minimum}/1732 = {maximum}/3464 = 156/433; two-sided worst error 277/710")


if __name__ == "__main__":
    main()
