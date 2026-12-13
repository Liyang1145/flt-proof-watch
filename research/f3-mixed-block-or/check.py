"""Exact independent checks of mixed dimensions and the six-candidate portfolio."""
from fractions import Fraction
from itertools import product
from math import ceil
from random import Random

FIVE = Fraction(8431, 2256)
SIX = Fraction(347623, 68976)

def scores(n):
    return (FIVE**a * SIX**b for a in range(n//5+1)
            for b in range((n-5*a)//6+1))

def portfolio(n):
    return max(FIVE**a * SIX**((n-5*a)//6) for a in range(min(5,n//5)+1))

def eval_mle(table, q):
    total = 0
    for v, bit in enumerate(table):
        if bit:
            term = 1
            for i, x in enumerate(q):
                term *= x if (v>>i)&1 else 1-x
            total += term
    return total % 3

def test_product():
    rng = Random(264581)
    count = 0
    for i in range(3):
        for j in range(3):
            for p in range(3):
                for _ in range(9):
                    a = [rng.randrange(2) for _ in range(1<<i)]
                    b = [rng.randrange(2) for _ in range(1<<j)]
                    joined = [a[v & ((1<<i)-1)]*b[(v>>i) & ((1<<j)-1)]
                              for v in range(1<<(i+j+p))]
                    for q in product(range(3), repeat=i+j+p):
                        assert eval_mle(joined,q) == (eval_mle(a,q[:i])*eval_mle(b,q[i:i+j])) % 3
                        count += 1
    return count

def main():
    assert SIX**5 > FIVE**6
    cases = 0
    for n in range(181):
        vals = tuple(scores(n))
        assert max(vals) == portfolio(n)
        cases += len(vals)
    b41 = ceil(portfolio(41)/2)
    assert b41 == 30618
    assert ceil(max(SIX**(41//6), FIVE**(41//5))/2) == 19024
    print(f"{cases} feasible partitions through dimension 180; optimum matched within portfolio.")
    print(f"{test_product()} full ternary MLE queries, including zero-dimensional inputs and padding.")
    print(f"The mixed lower bound at 41 coordinates and error 1/3 is {b41}.")

if __name__ == "__main__":
    main()
