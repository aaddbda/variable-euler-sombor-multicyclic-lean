"""Small-order independent check, using unrestricted connected graph atlas entries."""
from collections import Counter, defaultdict
from math import isqrt
import networkx as nx

SCALE = 10**80
parameters = [(2*10**12+1,10**12),(21,10),(3,1),(10,1),(10**8,1)]
def interval(i,j,num,den):
    x = ((i-j)**2*den**2+i*j*num**2)*SCALE**2
    lo = isqrt(x//den**2)
    return lo, lo + (lo**2*den**2 != x)

def value(v,num,den):
    lo = hi = 0
    for (i,j),m in v.items():
        u,w = interval(i,j,num,den)
        lo += u*m
        hi += w*m
    return lo,hi

counts = defaultdict(Counter)
for g in nx.graph_atlas_g():
    n = len(g)
    k = g.number_of_edges()-n+1
    if k < 2 or n < max(4,2*k-2) or not nx.is_connected(g):
        continue
    deg = dict(g.degree())
    s = 2*k-2
    b = n-s
    c = min(3*s,2*b)
    optimal = Counter({(2,2): (2*b-c)//2, (2,3):c, (3,3):(3*s-c)//2})
    actual = Counter(tuple(sorted((deg[i],deg[j]))) for i,j in g.edges())
    match = set(deg.values()) <= {2,3} and actual[2,3]==c
    counts[n,k][match] += 1
    if match:
        assert all(actual[e]==optimal[e] for e in set(actual)|set(optimal))
    for num,den in parameters:
        lo,hi = value(actual,num,den)
        low,high = value(optimal,num,den)
        if match:
            assert (lo,hi)==(low,high)
        else:
            assert lo>high, (n,k,actual,num,den)
total = 0
print('n k graphs minimizers')
for (n,k),v in sorted(counts.items()):
    assert v[True]>0
    total += sum(v.values())
    print(n,k,sum(v.values()),v[True])
print('graphs',total,'graph-parameter pairs',total*len(parameters))
assert total==378
