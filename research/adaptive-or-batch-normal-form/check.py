"""Exact cross-check for all ternary reply oracles and depth-two trees on two queries."""
from fractions import Fraction as F
from itertools import product
from random import Random

ZERO = (0, 0)
ORACLES = tuple(product(range(3), repeat=2))

def trees(depth):
    if depth == 0:
        return (False, True)
    return (False, True) + tuple((q, children) for q in range(2)
                                  for children in product(trees(depth-1), repeat=3))

def run(t, oracle):
    while isinstance(t, tuple):
        q, children = t
        t = children[oracle[q]]
    return t

def zero_path(t):
    qs = []
    while isinstance(t, tuple):
        q, children = t
        qs.append(q)
        t = children[0]
    return qs

def weighted(weights, vals):
    return sum(w*v for w,v in zip(weights, vals))

def check():
    all_t = trees(2)
    comparisons = 0
    for t in all_t:
        for f in ORACLES:
            qs = zero_path(t)
            h = any(f[q] for q in qs)
            assert run(t,f) <= (run(t,ZERO) or h)
            if not h:
                assert run(t,f) == run(t,ZERO)
            comparisons += 1
    rng = Random(4834237)
    mix_checks = 0
    for trial in range(514):
        if trial == 0:
            ts = [False, True]
            w = [F(1), F(0)]
        elif trial == 1:
            ts = [True, False]
            w = [F(1), F(0)]
        else:
            ts = rng.choices(all_t,k=2+trial%7)
            nums = [rng.randint(1,73) for _ in ts]
            w = [F(n,sum(nums)) for n in nums]
        z = [run(t,ZERO) for t in ts]
        e = weighted(w,z)
        if e == 1:
            # Always-accept is the trivial normal form for this boundary.
            assert all(weighted(w,[run(t,f) for t in ts]) <= 1 for f in ORACLES)
            continue
        wr = [x*(1-y)/(1-e) for x,y in zip(w,z)]
        assert sum(wr) == 1
        alpha = (e+1)/2
        cmin = F(1)
        b = F(0)
        for f in ORACLES:
            p = weighted(w,[run(t,f) for t in ts])
            hit = weighted(wr,[any(f[q] for q in zero_path(t)) for t in ts])
            assert p <= e+(1-e)*hit
            if f != ZERO:
                cmin = min(hit,cmin)
                b = max(b,1-p)
            else:
                assert e+(1-e)*hit == e
            assert 0 <= hit <= 1
            mix_checks += 1
        assert cmin >= 1-b/(1-alpha)
        eps = (1-cmin)/(2-cmin)
        assert 0 <= eps <= F(1,2) and 1-eps/(1-eps) == cmin
    print(f"{len(all_t)} trees, {comparisons} tree/oracle pairs, {mix_checks} exact rational mixture/oracle checks.")

if __name__ == "__main__":
    check()
