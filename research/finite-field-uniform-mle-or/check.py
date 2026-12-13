#!/usr/bin/env python3
"""Independent exact checks over F2, F3, F4, F5 and F7."""
from itertools import product
from fractions import Fraction


class Field:
    def __init__(self, size):
        self.size = size
        if size == 4:
            self.add = lambda a, b: a ^ b
            self.neg = lambda a: a

            def mul4(a, b):
                p = (a if b & 1 else 0) ^ (a << 1 if b & 2 else 0)
                return p ^ 0b111 if p & 4 else p

            self.mul = mul4
        else:
            self.add = lambda a, b: (a + b) % size
            self.neg = lambda a: (-a) % size
            self.mul = lambda a, b: (a * b) % size

    def sub(self, a, b):
        return self.add(a, self.neg(b))

    def prod(self, seq):
        z = 1
        for x in seq:
            z = self.mul(z, x)
        return z

    def dot(self, a, b):
        total = 0
        for x, y in zip(a, b):
            total = self.add(total, self.mul(x, y))
        return total


def cubes(field, n):
    vertices = tuple(product((0, 1), repeat=n))
    grid = tuple(product(range(field.size), repeat=n))
    basis = [
        tuple(field.prod(t if b else field.sub(1, t) for t, b in zip(p, x)) for x in vertices)
        for p in grid
    ]
    return vertices, grid, basis


def main():
    table_checks = table_pairs = root_pairs = 0
    for q, top in ((2, 4), (3, 3), (4, 2), (5, 2), (7, 2)):
        field = Field(q)
        for n in range(top + 1):
            vertices, grid, basis = cubes(field, n)
            floor = (q - 1) ** n
            minimum = len(grid)
            for f in product(range(q), repeat=len(vertices)):
                if not any(f):
                    continue
                count = sum(field.dot(f, weights) != 0 for weights in basis)
                assert count >= floor, (q, n, f, count)
                minimum = min(minimum, count)
                table_checks += 1
                table_pairs += len(grid)
            assert minimum == floor
            singleton = tuple(int(all(x)) for x in vertices)
            assert sum(field.dot(singleton, w) != 0 for w in basis) == floor
            p_counts = [0] * len(grid)
            for root in grid:
                f = tuple(field.prod(field.sub(b, r) for b, r in zip(x, root)) for x in vertices)
                assert any(f)
                r_hits = 0
                for j, p in enumerate(grid):
                    expected = field.prod(field.sub(t, r) for t, r in zip(p, root))
                    assert field.dot(f, basis[j]) == expected
                    p_counts[j] += int(expected != 0)
                    r_hits += int(expected != 0)
                    root_pairs += 1
                assert r_hits == floor
            assert all(c == floor for c in p_counts)
            miss = Fraction(q**n - floor, q**n)
            for T in range(5):
                assert Fraction((q**n - floor)**T, q**(n*T)) == miss**T

    print(f"{table_checks:,} nonzero tables, {table_pairs:,} table/point pairs, {root_pairs:,} root/point pairs")


if __name__ == "__main__":
    main()
