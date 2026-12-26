"""Construct lower-bound witnesses independently, then check actual edge lists.
Finite stress test, supplemental to the arbitrary-order existence proof.
"""
from collections import Counter


def construct(k, n, right):
    s = 2*k - 2
    b = n - s
    if k == 2:
        # Internally disjoint paths between 0 and 1.
        lengths = (2, 2, n-3) if right and n >= 5 else (1, 2, n-2)
        ends = [(0, 1)]*3
        insert = [l-1 for l in lengths]
    else:
        ends = [(v, (v+1) % s) for v in range(s)]
        ends.extend((v, v + s//2) for v in range(s//2))
        insert = [0]*len(ends)
        used = min(b, len(ends)) if right else 0
        for i in range(used):
            insert[i] = 1
        insert[0] += b-used
    new = s
    for (u, v), r in zip(ends,insert,strict=True):
        for _ in range(r):
            yield u, new
            u = new
            new += 1
        yield u, v
    assert new == n


def check(k, n, right):
    adj = [set() for _ in range(n)]
    edges = list(construct(k,n,right))
    assert len(edges) == n+k-1
    for u, v in edges:
        assert 0 <= u < n and 0 <= v < n and u != v
        assert v not in adj[u]
        adj[u].add(v)
        adj[v].add(u)
    seen, stack = {0}, [0]
    while stack:
        u = stack.pop()
        for v in adj[u]:
            if v not in seen:
                seen.add(v)
                stack.append(v)
    assert len(seen) == n
    deg = list(map(len,adj))
    s = 2*k-2
    b = n-s
    assert Counter(deg) == Counter({2:b,3:s})
    m = sum(deg[u] != deg[v] for u,v in edges)
    expected = min(3*s,2*b) if right else (4 if k==2 else (2 if b else 0))
    assert m == expected, (k,n,right,m,expected)


count = 0
for k in range(2,51):
    for n in range(max(4,2*k-2),251):
        for right in (False,True):
            check(k,n,right)
            count += 1
print('Sharp witnesses validated:',count,'graphs, 2 <= k <= 50, max(4,2k-2) <= n <= 250')
