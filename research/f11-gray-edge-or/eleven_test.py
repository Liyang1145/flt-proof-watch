#!/usr/bin/env python3
"""Exact F_11 MLE-OR regression. Bit i is coordinate i (least significant first).

A truth table is an integer with bit x equal to f(x).  Full-table enumeration
stops at n=4.  The separate block count weights each of the 9^5 possible
fiber-count vectors by its number of Boolean realizations, not by sampling.
"""
from itertools import combinations, product
from math import comb, prod
from random import Random


def gray(j):
    return j ^ (j >> 1)


def queries(n):
    if n < 3:
        yield (6,) * n
        return
    m = 1 << (n - 3)
    for j in range(m):
        tail = [(gray(j) >> i) & 1 for i in range(n - 3)]
        if j < 5 * (m // 5):
            if j % 5 == 4:
                continue
            i = (gray(j) ^ gray(j + 1)).bit_length() - 1
            tail[i] = 5 if tail[i] else 7
        yield (6, 6, 6, *tail)


def mle_row(point):
    # Expand the multilinear basis on the entire Boolean cube.
    row = [1]
    for t in point:
        row = [a * (1 - t) % 11 for a in row] + [a * t % 11 for a in row]
    return row


def check_matrix(n, rows):
    size = 1 << n
    assert len(rows) == (size + 9) // 10
    if n < 3:
        assert rows == [[pow(size, -1, 11)] * size]
        return
    m = size // 8
    path = [gray(j) for j in range(m)]
    assert sorted(path) == list(range(m))
    assert all((a ^ b).bit_count() == 1 for a, b in zip(path, path[1:]))
    # Check every entry, including all zero entries outside each edge.
    ordered = [8 * tag + x for tag in path for x in range(8)]
    for r, row in enumerate(rows):
        edge = r < 4 * (m // 5)
        start = 8 * (r + min(r // 4, m // 5))
        expected = [0] * size
        weights = [2] * 8 + [5] * 8 if edge else [7] * 8
        expected[start:start + len(weights)] = weights
        assert [row[x] for x in ordered] == expected
        assert sum(row) % 11 == 1


def check_block(rows):
    # Canonical 4 x 5 matrix from the first actual block at n=7.
    a = [tuple(row[8 * gray(j)] for j in range(5)) for row in rows[:4]]
    weights = [comb(8, c) for c in range(9)]
    total = zero = 0
    for v in product(range(9), repeat=5):
        mass = prod(weights[c] for c in v)
        total += mass
        all_zero = True
        for i, row in enumerate(a):
            y = sum(x * c for x, c in zip(row, v)) % 11
            assert (y == 0) == (v[i + 1] == 4 * v[i] % 11)
            all_zero &= y == 0
        if all_zero:
            zero += mass
    assert (total, zero) == (1 << 40, 1)
    assert sum(weights[c] for c in range(9) if 7 * c % 11 == 0) == 1
    for seed in range(1, 11):
        assert max(seed * 4**i % 11 for i in range(5)) >= 9
    # Four vertices are not enough for this recurrence.
    assert [3 * 4**i % 11 for i in range(4)] == [3, 1, 4, 5]


def masks(rows):
    # Group *actual* basis coefficients to evaluate binary tables via popcount.
    return [[(w, sum(1 << x for x, a in enumerate(row) if a == w))
             for w in set(row) if w] for row in rows]


def value(table, row):
    return sum(w * (table & bits).bit_count() for w, bits in row) % 11


def check_deletions(n, packed):
    # Each individual query is necessary within this construction: find a
    # nonempty table whose only nonzero output is the designated row.
    blocks = (1 << n) // 40
    for r in range(len(packed)):
        if r < 4 * blocks:
            block, i = divmod(r, 4)
            table = sum(((1 << c) - 1) << (8 * gray(5 * block + j))
                        for j, c in zip(range(i + 1, 5), (3, 1, 4, 5)))
        else:
            table = 1 << (8 * gray(r + blocks))
        assert [j for j, row in enumerate(packed) if value(table, row)] == [r]


def large_tables():
    # At n=7, exhaust weights 0..3 and 125..128, then sample arbitrary tables.
    for k in range(4):
        for xs in combinations(range(128), k):
            t = sum(1 << x for x in xs)
            yield t
            yield ((1 << 128) - 1) ^ t
    rng = Random(11)
    for _ in range(20000):
        yield rng.getrandbits(128)


def main():
    if not __debug__:
        raise SystemExit("Run without -O: assertions are the tests.")
    entries = full = large = deletions = 0
    for n in range(11):
        rows = [mle_row(point) for point in queries(n)]
        check_matrix(n, rows)
        entries += len(rows) * (1 << n)
        packed = masks(rows)
        check_deletions(n, packed)
        deletions += len(rows)
        if n <= 4:
            for t in range(1 << (1 << n)):
                assert any(value(t, row) for row in packed) == bool(t)
                full += 1
        if n == 7:
            check_block(rows)
            for t in large_tables():
                assert any(value(t, row) for row in packed) == bool(t)
                large += 1
    print(f"n=0..10: {entries:,} MLE entries, {deletions} query-deletion witnesses")
    print(f"n=0..4: {full:,} Boolean truth tables (exhaustive)")
    print(f"n=7: {large:,} tables (extreme weights + 20,000 seeded draws)")
    print("One 40-bit block: 9^5 count vectors, weighted mass 2^40, zero-response mass 1")


if __name__ == "__main__":
    main()
