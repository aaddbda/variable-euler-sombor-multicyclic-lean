"""Prove the signs used in pruning, isolate all surviving crossing points and extract envelopes."""
from collections import Counter,defaultdict
from functools import lru_cache
from itertools import combinations
from math import isqrt,gcd
from pathlib import Path
import mpmath as mp
import csv,sys
mp.mp.dps=100
Q=2**240
S=2**360
A=[1,4,9,1,1]
B=[2,3,4,6,12]
pairs=[(1,2),(1,3),(1,4),(2,2),(2,3),(2,4),(3,3),(3,4),(4,4)]
def norm(v):
 return v[0]+2*v[5],v[1],v[2],v[4],v[7],2*v[3]+3*v[6]+4*v[8]
def delta(a,b):
 return tuple(x-y for x,y in zip(a,b))
def primitive(d):
 g=gcd(*d)
 if not g:return d
 return tuple(x//g for x in d)
def canonical(d):
 p=primitive(d)
 return max(p,tuple(-x for x in p))
@lru_cache(maxsize=30000)
def bounds(x):
 vals=[]
 for a,b in zip(A,B):
  z=(a*Q**2+b*x**2)*(S//Q)**2
  l=isqrt(z);h=l+(l*l!=z)
  u=b*x*(S//Q)*S
  vals.append((l,h,u//h,-(-u//l)))
 t=x*(S//Q);vals.append((t,t,S,S))
 return vals
def sign(d,x):
 a=b=0
 for c,(l,h,_,_) in zip(d,bounds(x)):
  a+=c*(l if c>=0 else h);b+=c*(h if c>=0 else l)
 if a>0:return 1
 if b<0:return -1
 assert a==b==0,(d,x,a,b)
 return 0
def box(d,x,y):
 # Independent enclosure of the function and its first derivative on [x,y].
 l=h=dl=dh=0
 for c,u,v in zip(d,bounds(x),bounds(y)):
  if c<0:u,v=v,u
  if c<0:l+=c*u[1];h+=c*v[0];dl+=c*u[3];dh+=c*v[2]
  else:l+=c*u[0];h+=c*v[1];dl+=c*u[2];dh+=c*v[3]
 return l,h,dl,dh
@lru_cache(None)
def roots(d):
 assert any(d)
 rr=set()
 def cut(x,y):
  l,h,dl,dh=box(d,x,y)
  if l>0 or h<0:return
  if x==0 and d[-1]==0:
   # Bound F'(t)/t away from zero on (0,y] even if F'(0)=0.
   dl=dh=0
   for c,b,u,v in zip(d,B,bounds(x),bounds(y)):
    dl+=c*b*S*S//(v[1] if c>0 else u[0])
    dh+=-(-c*b*S*S//(u[0] if c>0 else v[1]))
  if dl>0 or dh<0:
   a=sign(d,x);b=sign(d,y)
   if a==0 and x>0:rr.add((x,x))
   if b==0 and y<2*Q:rr.add((y,y))
   if a*b<0:
    while y-x>1:
     m=(x+y)//2;z=sign(d,m)
     if z==0:x=y=m;break
     if z==a:x=m
     else:y=m
    rr.add((x,y))
   return
  assert y-x>1,('unresolved',d,x,y)
  m=(x+y)//2;cut(x,m);cut(m,y)
 cut(0,2*Q)
 return sorted(rr)
def certify_prunes(name):
 ct=0
 for s in open('data/'+name+'.txt.cmp'):
  r,*t=map(int,s.split());d=tuple(t)
  if r==0:continue
  if r==2:assert not any(d);continue
  assert not roots(primitive(d)) and sign(d,Q)==r
  ct+=1
 print(name,'certified dominance comparisons',ct,flush=True)
def rows(name):
 for s in open('data/'+name+'.txt'):
  r,c,i,j,k,n,*t=s.split()
  v=list(map(int,t))
  assert len(v)%9==0
  yield (int(r),c,int(i),int(j),int(k),int(n)),tuple(tuple(v[i:i+9]) for i in range(0,len(v),9))
def endpoints(v):
 return (sum((j-i)*z for (i,j),z in zip(pairs,v)),sum((j+i)*z for (i,j),z in zip(pairs,v)))
def verify_vec(v,n,extra=1):
 assert sum(v)==n+extra and min(v)>=0
 inc=Counter()
 for (i,j),z in zip(pairs,v):inc[i]+=z;inc[j]+=z
 assert all(inc[k]%k==0 for k in inc) and sum(inc[k]//k for k in inc)==n
@lru_cache(None)
def envelope(r,vs):
 nvs=list(map(norm,vs)); events={}
 for u,v in combinations(nvs,2):
  d=canonical(delta(u,v))
  assert any(d)
  for z in roots(d):events.setdefault(z,set()).add(d)
 ev=sorted(events)
 last=0;wins=[]
 for (x,y) in ev+[(2*Q,2*Q)]:
  assert x-last>=2, ('overlap',ev)
  p=(last+x)//2
  b=0
  for i in range(1,len(vs)):
   if sign(delta(nvs[i],nvs[b]),p)==r:b=i
  assert all(sign(delta(nvs[b],q),p)==r for j,q in enumerate(nvs) if j!=b)
  if wins and wins[-1][1]!=b:
   d=canonical(delta(nvs[b],nvs[wins[-1][1]]))
   assert d in events[prev] and len(events[prev])==1
   wins.append((prev,b))
  elif not wins:wins.append((None,b))
  last=y;prev=x,y
 return wins
def fmt(v):return ' '.join(map(str,v))
def lam(t):return (mp.mpf(t)/Q)**2-2
def run(dest):
 dest=Path(dest);dest.mkdir(exist_ok=True)
 allroots={};counts=Counter();changes=Counter();num=Counter();tally=Counter();top={}
 with (dest/'events.csv').open('w') as f,(dest/'values.csv').open('w') as g:
  w=csv.writer(f,lineterminator='\n');z=csv.writer(g,lineterminator='\n')
  w.writerow(['mode','class','i','j','k','n','lambda','before','after','primitive'])
  z.writerow(['mode','class','i','j','k','n','at_minus2','at_plus2','first_vector','last_vector','events'])
  for name in ('min','max','trimin','trimax'):
   certify_prunes(name)
   for key,vs in rows(name):
    r,c,i,j,k,n=key
    for v in vs:verify_vec(v,n,2 if c=='R' else 1)
    best=envelope(r,vs)
    a,b=vs[best[0][1]],vs[best[-1][1]]
    z.writerow([*key,endpoints(a)[0],endpoints(b)[1],fmt(a),fmt(b),len(best)-1])
    counts[r,c]+=1;changes[r,c]+=bool(len(best)-1)
    for (_,u),(xy,v) in zip(best,best[1:]):
     x,y=xy
     d=primitive(delta(vs[v],vs[u]))
     label=mp.nstr((lam(x)+lam(y))/2,65)
     if xy not in allroots:allroots[xy]=set()
     allroots[xy].add(d);tally[r,c,d]+=1;num[r,c]+=1
     top[r,c]=max(top.get((r,c),-2.0),float(label))
     w.writerow([*key,label,fmt(vs[u]),fmt(vs[v]),fmt(d)])
 with (dest/'roots.csv').open('w') as f:
  w=csv.writer(f,lineterminator='\n');w.writerow(['lambda','t_lo_num','t_hi_num','t_den','primitive'])
  for (x,y),ds in sorted(allroots.items()):
   m=(lam(x)+lam(y))/2
   for d in sorted(ds):
    fun=lambda s:mp.fsum(z*mp.sqrt(i*i+j*j+s*i*j) for z,(i,j) in zip(d,pairs))
    check=mp.findroot(fun,m)
    assert abs(check-m)<mp.mpf('1e-69') and abs(fun(m))<mp.mpf('1e-68')
    print(mp.nstr(m,19),d)
    w.writerow([mp.nstr(check,65),x,y,Q,fmt(d)])
 with (dest/'summary.csv').open('w') as f:
  w=csv.writer(f,lineterminator='\n');w.writerow(['mode','class','cases','changed','events','highest'])
  for k in sorted(counts):w.writerow([*k,counts[k],changes[k],num[k],top.get(k,'')])
 print('completed',sum(counts.values()),'rows,',len(allroots),'distinct roots')
if __name__=='__main__':run(sys.argv[1] if len(sys.argv)>1 else 'results')
