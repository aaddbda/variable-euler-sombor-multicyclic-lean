"""Independent scalar optimisation for every fixed core and pooled class.
Edge weights are floored to units 10^-85, with 40 units tolerance for tie rounding.
"""
from itertools import combinations_with_replacement,product
from functools import lru_cache
from math import isqrt
from collections import defaultdict
import sys
from certify import rows,pairs
N=35
S=10**85
def check(L,sgn):
 W={(i,j):sgn*isqrt((i*i+j*j)*S*S+i*j*L*(S*S//10000)) for i in range(1,5) for j in range(1,5)}
 def combine(a,b,off=0):
  out={}
  for i,x in a.items():
   for j,y in b.items():
    s=i+j
    if s<=N and (s not in out or x+y+off>out[s]):out[s]=x+y+off
  return out
 def relax(out,s,v):
  if s not in out or v>out[s]:out[s]=v
 # A tree below a fixed parent. Choose the multiset of subtree orders.
 @lru_cache(None)
 def tree(p,size):
  return max(sum(tree(k+1,a) for a in parts)+W[p,k+1] for k in range(4) for parts in decom(size-1,k,1))
 @lru_cache(None)
 def decom(s,k,lo):
  if k==0:return [()] if s==0 else []
  return [(i,)+q for i in range(lo,s//k+1) for q in decom(s-i,k-1,i)]
 def vertex(d,core):
  return {s:max(sum(tree(d,a) for a in r) for r in dec) for s in range(1,N+1)
          if (dec:=decom(s-1,d-core,1))}
 deco={(d,c):vertex(d,c) for c in [2,3,4] for d in range(c,5)}
 @lru_cache(None)
 def path(l,d,e):
  if l==1:return {0:W[d,e]}
  out={}
  for t in [2,3,4]:
   for s,v in combine(path(l-1,d,t),deco[t,2],W[t,e]).items():relax(out,s,v)
  return out
 @lru_cache(None)
 def arm(a,b,c,d):
  return combine(combine(path(a,c,c),deco[c,3]),combine(path(b,d,d),deco[d,3]))
 expected={}
 def record(t,i,j,k,r):
  keys={(t,i,j,k),(t.lower(),0,0,0),('G',0,0,0)}
  if t=='T':pq=[sorted([i+j,i+k]),sorted([i+j,j+k]),sorted([i+k,j+k])]
  else:pq=[(i,j)]
  for p,q in pq:keys.update([('P',p,q,0),('X' if t=='T' else 'Y',p,q,0)])
  for s,v in r.items():
   if 5<=s<=N:
    for h in keys:relax(expected,(*h,s),v)
 for a in range(3,N+1):
  for b in range(a,N+2-a):
   record('F',a,b,0,combine(combine(path(a,4,4),path(b,4,4)),{1:0}))
   for c,d in product((3,4),repeat=2):
    for k in range(1,N+2-a-b):
     record('D',a,b,k,combine(arm(a,b,c,d),path(k,c,d)))
 for a in range(1,N):
  for b in range(max(a,2),N+1):
   if a+2*b>N+1:break
   for c,d in combinations_with_replacement((3,4),2):
    first=combine(combine(deco[c,3],path(b,c,d)),deco[d,3])
    first=combine(first,path(a,d,c))
    for k in range(b,N+2-a-b):record('T',a,b,k,combine(first,path(k,c,d)))
 tested=len(expected)
 for key,vs in rows('max' if sgn==1 else 'min'):
  result=expected.pop(key[1:])
  actual=max(sum(u*W[e] for u,e in zip(v,pairs)) for v in vs)
  assert abs(actual-result)<=40,(key,vs,actual,result)
 assert not expected
 print('passed',L/10000,sgn,tested,flush=True)
if __name__=='__main__':
 for l in ([-20000,-19990,-19460,-19440,-18000,-15000,-11000,-10004,-10003,-10000,0,10000,19900,20000] if len(sys.argv)==1 else map(int,sys.argv[1:])):
  for s in (-1,1):check(l,s)
