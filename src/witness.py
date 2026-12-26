"""Verify both explicit infinite families, all predicted global maxima and the graph atlas."""
import networkx as nx
from collections import Counter,defaultdict
from itertools import combinations
from certify import pairs,rows,envelope,delta,norm,roots,sign,canonical,Q
from lemmas import A,H,J,sole
def vec(G,c=2):
 n=len(G)
 assert nx.is_connected(G) and not G.is_multigraph() and not nx.number_of_selfloops(G)
 assert G.number_of_edges()==n+c-1 and max(dict(G.degree).values())<=4
 t=Counter(tuple(sorted([G.degree[u],G.degree[v]])) for u,v in G.edges)
 return tuple(t[e] for e in pairs)
def family(q,r,two):
 g=nx.cycle_graph(3)
 nx.add_cycle(g,[0]+list(range(3,q+2)))
 start=q+2
 if two:
  nx.add_path(g,[2,start,start+1]);start+=2
 nx.add_path(g,[1]+list(range(start,q+2+r)))
 return g
def maximal(n,z,y,extra=0):
 h=(n+2-z)//3
 assert 3*h==n+2-z
 g=nx.Graph()
 if y:
  assert z==2 and h>=3
  nx.add_path(g,range(h));g.add_edges_from((h,i) for i in range(3))
 else:
  assert h>=2 and z>=extra
  links=[(0,1),(0,1),(0,1)] if h==2 else [(i,(i+1)%h) for i in range(h)]+[(0,min(2,h-1))]
  # Put subdivisions on the chord / redundant parallel links first.
  k=h
  for j,(a,b) in enumerate(reversed(links)):
   length=1+(j<z-extra)+(j==0 and extra)
   nx.add_path(g,[a]+list(range(k,k+length-1))+[b]);k+=length-1
 for i in range(h):
  for _ in range(4-g.degree[i]):g.add_edge(i,len(g))
 assert len(g)==n
 return vec(g)
def phase(n):
 r=3-n%4;z=(n+5-3*r)//4;d=(n+2)%3
 w=[]
 for u in ([maximal(n,z+3,0,1)] if r==3 else [])+[maximal(n,z,0),maximal(n,d,0)]+([maximal(n,2,1)] if d==2 else []):
  if not w or w[-1]!=u:w.append(u)
 return w
def atlas():
 raw=defaultdict(set);count=Counter()
 for g in nx.graph_atlas_g():
  n=len(g);c=g.number_of_edges()-n+1
  if c not in (2,3) or n<3+c or not nx.is_connected(g) or max(dict(g.degree).values())>4:continue
  count[c,n]+=1
  v=vec(g,c)
  if c==3:raw['R',0,0,0,n].add(v);continue
  raw['G',0,0,0,n].add(v)
  core=nx.k_core(g,2)
  lens=sorted(len(t) for t in nx.simple_cycles(core))
  if len(lens)==3:
   s=sum(lens)//2
   a,b,d=sorted(s-l for l in lens)
   key=('T',a,b,d,n)
  else:
   a,b=lens;d=len(core)+1-a-b;key=('F' if d==0 else 'D',a,b,d,n)
  raw[key].add(v)
 for name in ['max','min','trimax','trimin']:
  for (s,c,i,j,k,n),vs in rows(name):
   if n>7 or c not in 'GRTDF':continue
   truth=tuple(sorted(raw[c,i,j,k,n]))
   assert set(vs)<=set(truth)
   assert [norm(vs[y]) for _,y in envelope(s,vs)]==[norm(truth[y]) for _,y in envelope(s,truth)]
 print('Atlas accepted graph counts by (cyclomatic number,n)',sorted(count.items()))
def verify():
 atlas()
 g1,g2,g3=map(sole,[J,A,H])
 for n in range(8,201):
  w=phase(n)
  expected=([g1] if n%4==0 else [])+([g2] if (n+5-3*(3-n%4))//4!=(n+2)%3 else [])+([g3] if n%3==0 else [])
  assert [z for z,_ in envelope(1,tuple(w)) if z]==expected
 for (s,c,i,j,k,n),vs in rows('max'):
  if c=='G' and n>=8:assert phase(n)==[vs[u] for _,u in envelope(s,vs)]
 for (s,c,i,j,k,n),vs in rows('min'):
  if c=='F' and i==3 and (r:=n-j-2)>=4:
   assert [vec(family(j,r,b)) for b in [True,False]]==[vs[u] for _,u in envelope(s,vs)]
  if c=='G':assert vs==((0,0,0,n-4,4,0,1,0,0),)
 print('All free-n templates 8..200, all 378 F(3,q) changes, and all unrestricted minima through 35 passed.')
if __name__=='__main__':verify()

def high_family(q,b):
 g=nx.cycle_graph(3)
 nx.add_cycle(g,[0]+list(range(3,q+2)))
 if not b:g.add_edge(1,len(g))
 for i in list(g):
  d=(3 if i==2 else 4) if b else (2 if i in (2,3) else 4)
  for _ in range(d-g.degree[i]):g.add_edge(i,len(g))
 assert len(g)==3*q+3
 return vec(g)
if __name__=='__main__':
 for q in range(3,101):
  u,v=[high_family(q,b) for b in (False,True)]
  assert delta(v,u)==(0,1,0,0,0,-4,0,2,1)
 for (s,c,i,q,k,n),vs in rows('max'):
  if c=='F' and i==3 and n==3*q+3:
   assert [vs[u] for _,u in envelope(s,vs)][-2:]==[high_family(q,b) for b in (False,True)]
 print('F(3,q) top pair checked through q=100, envelope through q=10')
