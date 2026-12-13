"""Exhaust the critical-pair count over every clause, including contradictory signs."""
from itertools import product
from collections import Counter

def check(n):
    # For each assignment x, the bitmask of clauses with B(x)=0 is represented
    # indirectly by the mask of literals not satisfied by x.
    allbits=(1<<n)-1
    falses=[(allbits ^ x) | (x<<n) for x in range(1<<n)]
    freq=[0]*(1<<(2*n))
    for x,i in product(range(1<<n),range(n)):
        fi=falses[x^(1<<i)]
        # Exactly one newly false literal. Every subset of remaining false
        # literals can be included in a clause for which this pair is critical.
        bit=fi & ~falses[x]
        assert bit.bit_count()==1
        slack=fi ^ bit
        y=slack
        while True:
            freq[y|bit]+=1
            if y==0:break
            y=(y-1)&slack
    c=Counter()
    for mask,total in enumerate(freq):
        m=mask.bit_count()
        compatible=((mask&allbits)&(mask>>n))==0
        target=m*(1<<(n-m)) if compatible else 0
        assert total==target,(n,mask,total,target)
        c['clauses']+=1
        c['compatible' if compatible else 'tautological']+=1
        c['oversized']+=int(m>n)
        c['critical_pairs']+=total
    return c

summary=Counter()
for n in range(11):
    summary.update(check(n))
print('n=0..10',dict(summary))
