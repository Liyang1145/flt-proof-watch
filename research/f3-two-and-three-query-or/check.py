"""Check fixed rational certificates using direct F3 interpolation, not an LP solver."""
from fractions import Fraction as F
from itertools import combinations_with_replacement
from pathlib import Path
import json

def evaluate(mask, q):
    value = 0
    for corner in range(8):
        if mask >> corner & 1:
            term = 1
            for i in range(3):
                a = q // 3**i % 3
                term *= a if (corner >> i & 1) else 1 - a
            value += term
    return value % 3

def test(t):
    root = Path(__file__).resolve().parent
    raw_p, raw_d, val = json.loads((root/f"cert{t}.json").read_text())
    value = F(*val)
    primal = [(qs,F(*w)) for qs,w in raw_p]
    dual = [(x,F(*w)) for x,w in raw_d]
    assert sum(w for _,w in primal) == sum(w for _,w in dual) == 1
    assert all(w > 0 and len(qs) == t and all(q in range(27) for q in qs) for qs,w in primal)
    assert all(w > 0 and 1 <= x <= 255 for x,w in dual)
    table = [[evaluate(x,q)!=0 for q in range(27)] for x in range(256)]
    assert not any(table[0])
    def hit(x, qs):
        return any(table[x][q] for q in qs)
    p = tuple(sum(w for qs,w in primal if hit(x,qs)) for x in range(1,256))
    batches = tuple(combinations_with_replacement(range(27), t))
    d = tuple(sum(w for x,w in dual if hit(x,qs)) for qs in batches)
    assert min(p) == max(d) == value
    error = (1-value)/(2-value)
    assert (value,error) == {2:(F(21,26),F(5,31)),3:(F(26,27),F(1,28))}[t]
    print(f"T={t}: {len(batches)} query multisets, {255*len(primal)+len(batches)*len(dual)} certificate hit checks, coverage {value}, error {error}.")

if __name__ == "__main__":
    test(2)
    test(3)
