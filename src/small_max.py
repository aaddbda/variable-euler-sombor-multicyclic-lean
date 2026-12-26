"""Exhaust all connected chemical bicyclic atlas entries on 4 through 7 vertices.
Use the continuous radical envelope, including a separate endpoint check.
"""
from collections import Counter
import networkx as nx
from certify import Q, pairs, norm, endpoints, envelope, lam, mp, roots, delta

expected = {
    4: [(0,0,0,0,4,0,1,0,0)],
    5: [(0,0,1,0,2,2,0,1,0)],
    6: [(0,0,2,0,0,4,0,0,1)],
    7: [(0,0,2,0,0,6,0,0,0), (0,0,3,0,1,1,0,2,1)],
}
atlas = nx.graph_atlas_g()
for n, requested in expected.items():
    functions = {}
    graphs = 0
    for g in atlas:
        if len(g) != n or g.number_of_edges() != n + 1 or not nx.is_connected(g):
            continue
        d = dict(g.degree())
        if max(d.values()) > 4:
            continue
        graphs += 1
        c = Counter(tuple(sorted((d[u], d[v]))) for u,v in g.edges())
        v = tuple(c[e] for e in pairs)
        assert sum(v) == n + 1
        functions.setdefault(norm(v),set()).add(v)
    vecs = tuple(min(vs) for vs in functions.values())
    wins = envelope(1,vecs)
    assert len(wins) == len(requested)
    for (bracket, i), v in zip(wins,requested):
        assert v in functions[norm(vecs[i])]
        if bracket is not None:
            x,y = bracket
            assert roots(delta(norm(requested[1]),norm(requested[0]))) == [bracket]
            assert n == 7 and -11082*Q**2 < 10000*(x*x-2*Q**2)
            assert 10000*(y*y-2*Q**2) < -11081*Q**2
            print('n=7 switch',mp.nstr(lam(x),35),'t bracket numerators',x,y,'denominator',Q)
    for end in (0,1):
        assert endpoints(requested[-end])[end] == max(endpoints(v)[end] for v in vecs)
    if n == 4:
        assert graphs == 1
    print('n',n,'graphs',graphs,'functions',len(vecs),'maximizers by interval',requested)
