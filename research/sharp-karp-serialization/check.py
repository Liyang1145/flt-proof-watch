"""Independent construction and scalar length checks for the public encoders."""
from fractions import Fraction
from itertools import chain, product
from random import Random

def bits(n):
    while n:
        yield n & 1
        n >>= 1

def enc_nat(n):
    return [b for a in bits(n) for b in (1, a)] + [0]

def enc_list(enc, xs):
    return list(chain.from_iterable([1]+enc(x) for x in xs)) + [0]

def payload(v, matrix):
    return enc_nat(v) + enc_list(lambda r: enc_list(enc_nat,r), matrix) + enc_nat(v)

def predicted(v, twos):
    return 2*len(enc_nat(v)) + 1 + 2*v + 4*v*v + 2*twos

def check():
    mats = 0
    for xs in product((1,2), repeat=9):
        d = [xs[i:i+3] for i in (0,3,6)]
        assert len(payload(3,d)) == predicted(3,xs.count(2))
        mats += 1
    rng = Random(688482)
    for v in range(4,33):
        for _ in range(32):
            d = [[rng.choice((1,2)) for _ in range(v)] for _ in range(v)]
            assert len(payload(v,d)) == predicted(v,sum(r.count(2) for r in d))
            mats += 1
    checks = 0
    for v in range(3,129):
        edge_bits = v*(v-1)//2
        for d in range(v*v+1):
            assert 3*predicted(v,d) <= 71*edge_bits
            checks += 1
        all_twos = [[2]*v for _ in range(v)]
        assert len(payload(v,all_twos)) == 2*len(enc_nat(v))+1+2*v+6*v*v
        mats += 1
    assert len(payload(3,[[2]*3 for _ in range(3)])) == 71
    assert Fraction(71,3) > 23 and Fraction(71,3) <= 24
    print(f"{mats} explicit encoded matrices; {checks} exact length/count cases through v=128.")
    print("Exact uniform ratio 71/3; least integer factor 24.")

if __name__ == "__main__":
    check()
