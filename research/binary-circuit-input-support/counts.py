"""Inclusion-exclusion cross-check, independent of the exhaustive traversal."""
from collections import Counter
from math import comb, perm, prod
from pathlib import Path
stats=Counter()
for g in range(4):
    for r in range(8):
        b, d = r+g+1, 2*g+1
        ways = b**d
        stats['duplicate'] += ways - perm(b,d)
        stats['no_inputs'] += (g+1)**d
        stats['out_of_range'] += ways-(b-1)**d
        stats['self_or_future'] += ways-b*prod((r+1+i)**2 for i in range(g))
        for k in range(min(r,d)+1):
            # Exactly k named input values appear among all pointer slots.
            count = comb(r,k)*sum((-1)**i*comb(k,i)*(g+1+k-i)**d for i in range(k+1))
            stats['ptr'] += count
            stats['equal_to_bound'] += count*(k==d)
            stats['tight_capped'] += count*(k==min(r,d))
            circuits = count*16**g
            for field, total in [('circuits',circuits),('assignments',circuits*2**r),
                                 ('verified_pairs',circuits*2**(2*r-k))]:
                stats[field]+=total
                if r<=3 and g<=2:
                    stats[{'circuits':'direct_circuits','assignments':'direct_inputs','verified_pairs':'direct_pairs'}[field]]+=total
measured = dict(x.split('=') for x in Path(__file__).with_name('results.txt').read_text().splitlines() if x.count('=')==1)
for key,total in stats.items():
    assert int(measured[key])==total, (key, measured[key], total)
    print(key,total)
print('PASS')
