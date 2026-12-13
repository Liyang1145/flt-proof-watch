#!/usr/bin/env python3
"""Audit the rational primal/dual certificate without a solver."""
from fractions import Fraction
from itertools import product
from math import prod

corners = tuple(product(range(2), repeat=3))
queries = tuple(product(range(3), repeat=3))
vertices = tuple(range(8))
H = {(0, 7), (1, 6), (2, 5), (3, 4)}


def bit_pattern(mask):
    return tuple(i for i in vertices if mask >> i & 1)


def query_weight(query):
    return {1: 4, 2: 5, 3: 21}.get(query.count(2), 0)


def witness_weight(mask):
    accepted = bit_pattern(mask)
    if len(accepted) == 1:
        return 48
    if len(accepted) == 3:
        a, b, c = accepted
        if sum((i ^ j).bit_count() == 1 for i, j in [(a, b), (a, c), (b, c)]) == 2:
            return 12
    if len(accepted) == 6 and tuple(i for i in vertices if i not in accepted) in H:
        return 30
    return 0


def main():
    primal, dual = {q: query_weight(q) for q in queries}, {
        f: witness_weight(f) for f in range(256)
    }
    assert sum(primal.values()) == 99
    assert sum(dual.values()) == 792 and dual[0] == 0
    is_hit = {}
    for f, q in product(range(256), queries):
        active = bit_pattern(f)
        direct = sum(
            prod(t if b else 1 - t for t, b in zip(q, corners[i])) for i in active
        ) % 3
        face_count = sum(
            all(t == 2 or t == b for t, b in zip(q, corners[i])) for i in active
        )
        assert direct == (2 ** q.count(2) * face_count) % 3
        is_hit[f, q] = int(direct != 0)
    lower = min(sum(primal[q] * is_hit[f, q] for q in queries) for f in range(1, 256))
    upper = max(sum(dual[f] * is_hit[f, q] for f in range(256)) for q in queries)
    assert (lower, upper) == (48, 384)
    assert Fraction(lower, 99) == Fraction(upper, 792) == Fraction(16, 33)
    sizes = tuple(sum(w == c for w in dual.values()) for c in (48, 12, 30))
    assert sizes == (8, 24, 4)
    print(f"MLE/face identity: {len(is_hit)} checks; query/witness tickets: 99/792")
    print(f"Minimum {lower}/99 = maximum {upper}/792 = 16/33; witness orbits {sizes}.")


if __name__ == "__main__":
    main()
