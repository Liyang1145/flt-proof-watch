#!/usr/bin/env python3
"""Exact finite stress checks for the unary rank-one and abstract cycle cases."""

from itertools import product
from math import gcd


def trace(d, h, x, limit):
    out = []
    a, b = x
    for _ in range(limit + 1):
        out.append(a)
        a, b = a - d * b, b - h * b
    return out


def main():
    register_cases = 0
    finite_witnesses = 0
    observed_max = 0
    for d, h, a, b, e, g, c, f in product((-1, 0, 1), repeat=8):
        left = trace(d, h, (a, b), 8)
        right = trace(e, g, (c, f), 8)
        scores = [x * y for x, y in zip(left, right)]
        n = next((i for i in range(1, len(scores)) if scores[i]), None)
        register_cases += 1
        if n is None:
            continue
        finite_witnesses += 1
        observed_max = max(observed_max, n)
        assert n <= 4
        # Rows are queried at suffixes of lengths n-i, for positive prefix i.
        matrix = [[scores[n - i + j] for j in range(1, n + 1)] for i in range(1, n + 1)]
        assert all(matrix[i][i] == scores[n] != 0 for i in range(n))
        assert all(matrix[i][j] == 0 for i in range(n) for j in range(i))
    cycles = 0
    for r, s in product(range(1, 31), repeat=2):
        first = next(n for n in range(1, r * s + 1) if n % r == n % s == 0)
        assert first * gcd(r, s) == r * s
        assert (first == r * s) == (gcd(r, s) == 1)
        cycles += 1
    print(f"{register_cases} register pairs; {finite_witnesses} nonzero within 8; "
          f"max observed shortest length {observed_max}; {cycles} cycle pairs")


if __name__ == "__main__":
    main()
