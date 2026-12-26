"""Exhaust the small simple connected graph atlas, allowing degrees above four."""
import networkx as nx
from collections import Counter,defaultdict
from math import isqrt
from itertools import groupby
from functools import lru_cache
S=10**80
params=[-2000,-1999,-1945,-1000,-1,0,1000,1999,2000]
records=defaultdict(list)
for g in nx.graph_atlas_g():
 n=len(g);k=g.number_of_edges()-n+1
 if k<2 or n<2*k-2 or not nx.is_connected(g):continue
 d=dict(g.degree)
 a=sum(x==1 for x in d.values())
 h=sum(x>=3 for x in d.values())
 cut=sum((d[i]>=3)!=(d[j]>=3) for i,j in g.edges)
 e=sum(d[i]>=3 and d[j]>=3 for i,j in g.edges)
 c=4 if k==2 else 0 if n==2*k-2 else 2
 assert cut==2*h+(2*k-2)+a-2*e
 assert a+cut>=c and e*2<=h*(h-1)
 if n==2*k-2:
  # Cubic case. H may be all of V, and irregular graphs may have no 2-vertices.
  pass
 D=sum((x-2)*(x-3)//2 for x in d.values())
 assert sum(x*x for x in d.values())==4*n+10*(k-1)+2*D
 vals=[]
 for L in params:
  def w(i,j):return isqrt(((i*i+j*j)*1000+L*i*j)*S*S//1000)
  t=w(1,1)
  val=sum(w(d[i],d[j]) for i,j in g.edges)
  target=(2*n+5*(k-1))*t+c*(w(2,3)-5*t//2)
  if n==2*k-2:want=D==0
  elif L==-2000:want=max(d.values())<=3 and a+cut==c
  elif L==2000:want=D==0
  else:want=D==0 and cut==c
  assert val>=target-50 and (abs(val-target)<=50)==want,(n,k,L,d,cut,val,target)
  vals.append(want)
 records[n,k].append((max(d.values()),vals))
for key,s in sorted(records.items()):
 col=[sum(v[i] for m,v in s) for i in range(len(params))]
 assert min(col)>0
 print('n,k',key,'graphs',len(s),'Dmax',max(x[0] for x in s),'min counts',col)
print('total',sum(map(len,records.values())))
