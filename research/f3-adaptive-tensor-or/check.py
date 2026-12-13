#!/usr/bin/env python3
"""Exact independent checks of interpolation, tensorization, and zero traces."""
from fractions import Fraction
from itertools import permutations, product
from math import prod
from random import Random

POINTS = tuple(product(range(3), repeat=4))
COEFF = tuple(tuple(prod(t if x >> j & 1 else 1 - t for j, t in enumerate(q)) % 3
                    for x in range(16)) for q in POINTS)


def evaluate(mask, q):
    return sum(c for i, c in enumerate(COEFF[q]) if mask >> i & 1) % 3


def dual():
    answer = {}
    for mask, weight in ((1, 78), (7, 13), (126, 19), (28665, 15)):
        xs = [i for i in range(16) if mask >> i & 1]
        orbit = set()
        for permutation in permutations(range(4)):
            ys = [sum(((x >> j) & 1) << permutation[j] for j in range(4)) for x in xs]
            orbit.update(sum(1 << (y ^ flip) for y in ys) for flip in range(16))
        assert not orbit.intersection(answer)
        answer.update(dict.fromkeys(orbit, weight))
    assert len(answer) == 168 and sum(answer.values()) == 3464
    return answer


def expand_direct(masks, qs):
    total = 0
    for xs in product(range(16), repeat=len(masks)):
        if all(m >> x & 1 for m, x in zip(masks, xs)):
            total += prod(COEFF[q][x] for q, x in zip(qs, xs))
    return total % 3


def tree(rng, blocks, depth):
    if depth == 0:
        return bool(rng.randrange(2))
    q = tuple(rng.randrange(81) for _ in range(blocks))
    return (q, tuple(tree(rng, blocks, depth - 1) for _ in range(3)))


def zero_path(a):
    while not isinstance(a, bool):
        q, nexts = a
        yield q
        a = nexts[0]


def run(a, lookup):
    while not isinstance(a, bool):
        q, nexts = a
        a = nexts[lookup(q)]
    return a


def main():
    rng = Random(439277)
    witness = dual()
    responses = {x: tuple(evaluate(x, q) for q in range(81)) for x in witness}
    hit_mass = [sum(w for x, w in witness.items() if responses[x][q]) for q in range(81)]
    assert max(hit_mass) == 1248
    alpha = Fraction(156, 433)
    assert all(Fraction(a * b, 3464**2) <= alpha**2 for a, b in product(hit_mass, repeat=2))

    interpolations = 0
    masks_pool = [0, 1, 7, 126, 28665, 65535, *witness]
    for blocks in range(4):
        for _ in range(96):
            masks = [rng.choice(masks_pool) for _ in range(blocks)]
            qs = [rng.randrange(81) for _ in range(blocks)]
            assert expand_direct(masks, qs) == prod(evaluate(x, q) for x, q in zip(masks, qs)) % 3
            interpolations += 1

    checked = 0
    for blocks in (1, 2):
        worlds = list(product(witness, repeat=blocks))
        W = 3464**blocks
        for depth in (1, 2, 3, 4):
            trees = [tree(rng, blocks, depth) for _ in range(3)]
            seed_weights = [1, 2, 3]
            zero_accept = [run(t, lambda _q: 0) for t in trees]
            e = Fraction(sum(w * b for w, b in zip(seed_weights, zero_accept)), sum(seed_weights))
            accepted_weight = 0
            for masks in worlds:
                mass = prod(witness[m] for m in masks)

                def lookup(qs):
                    return prod(responses[x][q] for x, q in zip(masks, qs)) % 3

                for t, z, seed_weight in zip(trees, zero_accept, seed_weights):
                    a = run(t, lookup)
                    assert not (a and not z) or any(lookup(q) for q in zero_path(t))
                    accepted_weight += mass * seed_weight * a
                    checked += 1
            assert Fraction(accepted_weight, W * sum(seed_weights)) <= e + (1-e) * depth * alpha**blocks

    scenario = Fraction(1, 2) * (1 / alpha)**8
    minimum = -(-scenario.numerator // scenario.denominator)
    print(interpolations, "full tensor expansions; 6,561 two-block hit caps")
    print(checked, "adaptive seed/world pairs; 32 coordinates and error 1/3 require at least", minimum, "queries")


if __name__ == "__main__":
    main()
