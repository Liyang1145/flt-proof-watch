"""Independent exact arithmetic check of each dimension and each actual query."""
from fractions import Fraction
from itertools import permutations, product
from math import comb, factorial, ceil

DATA = (
    (5, (1, 7, 0x2a00a8, 0x51454551, 0xbed7d7be),
     (2256, 2820, 1780, 1005, 570), 8431, 2256,
     ((1, 5, 10, 10, 5, 1), (3, 13, 21, 15, 4, 0), (6, 24, 30, 12, 0, 0),
      (12, 44, 36, 4, 0, 0), (24, 80, 16, 0, 0, 0))),
    (6, (1, 7, 0xe700000000, 0x1551544554451551, 0x6ff6f99ff99f6ff6),
     (68976, 61968, 160544, 42684, 13451), 347623, 68976,
     ((1, 6, 15, 20, 15, 6, 1), (3, 16, 34, 36, 19, 4, 0), (6, 30, 54, 42, 12, 0, 0),
      (24, 104, 96, 16, 0, 0, 0), (48, 192, 48, 0, 0, 0, 0))),
)

def test(data):
    n, masks, weights, den, cap, profiles = data
    size = 1 << n
    assert sum(weights) == den
    assert all(0 < mask < (1 << size) for mask in masks)
    faces = []
    for q in product(range(3), repeat=n):
        d = q.count(2)
        face = sum(1 << v for v in range(size)
                   if all(t == 2 or t == (v >> i) & 1 for i, t in enumerate(q)))
        assert face.bit_count() == 2 ** d
        faces.append((d, face))
    orbit = [dict() for _ in masks]
    for sigma in permutations(range(n)):
        relocated = tuple(sum(((v >> j) & 1) << sj for j, sj in enumerate(sigma))
                          for v in range(size))
        for mask, counts in zip(masks, orbit):
            points = tuple(relocated[v] for v in range(size) if mask >> v & 1)
            for flip in range(size):
                m = sum(1 << (v ^ flip) for v in points)
                counts[m] = counts.get(m, 0) + 1
    orbit_size = factorial(n) * size
    assert all(sum(c.values()) == orbit_size and len(set(c.values())) == 1 for c in orbit)
    actual = [[0] * (n + 1) for _ in masks]
    sizes = [comb(n, d) * 2 ** (n - d) for d in range(n + 1)]
    max_mass = 0
    checks = 0
    for d, face in faces:
        mass = 0
        for i, (mask, weight, counts) in enumerate(zip(masks, weights, orbit)):
            actual[i][d] += (mask & face).bit_count() % 3 != 0
            hits = sum(times for m, times in counts.items() if (m & face).bit_count() % 3 != 0)
            assert hits * sizes[d] == orbit_size * profiles[i][d]
            mass += weight * hits
            checks += len(counts)
        assert mass <= cap * orbit_size
        max_mass = max(max_mass, mass)
    assert tuple(map(tuple, actual)) == profiles
    assert sum(sizes) == len(faces)
    assert max_mass == cap * orbit_size
    print(f"{n} coordinates: {len(faces)} queries, {checks} distinct mask/query pairs, "
          f"exact certificate cap {Fraction(max_mass, orbit_size * den)}.")
    return checks

if __name__ == "__main__":
    print(f"Total checked pairs: {sum(map(test, DATA))}.")
    assert Fraction(2256, 8431)**4 < Fraction(156, 433)**5
    assert Fraction(68976, 347623)**2 < Fraction(156, 433)**3
    assert Fraction(68976, 347623)**5 < Fraction(2256, 8431)**6
    assert ceil(Fraction(347623, 68976)**6 / 2) == 8193
