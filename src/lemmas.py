"""Scalar inequalities used in the unrestricted-order arguments.
All tests use integer enclosures at dyadic endpoints. Each coefficient tuple
refers to w12, w13, w14, w23, w34, t with t = sqrt(lambda+2).
"""
from certify import Q,roots,sign,lam,mp
class V(tuple):
 def __add__(self,y):return V(x+z for x,z in zip(self,y))
 def __neg__(self):return V(-x for x in self)
 def __sub__(self,y):return self+(-y)
 def __rmul__(self,y):return V(x*y for x in self)
def basis(i):return V(int(i==j) for j in range(6))
u,v,w,x,y,t=map(basis,range(6))
W={(1,2):u,(1,3):v,(1,4):w,(2,3):x,(2,4):2*u,(3,4):y}
def f(i,j):return i*t if i==j else W[min(i,j),max(i,j)]
def P(i,j):return f(i,4)+f(j,4)-f(i,j)-4*t
def p(i,j):return 2*f(i,j)-(i+j)*t # doubled for integrality
A=2*w+16*t-12*u # 3 C2
H=8*u-w-3*y # C3-2C2
B=2*A+3*H # 3 C3
J=A+P(2,2)
L=2*t+p(1,2)+p(2,3)
def sole(d):
 (z,)=roots(d)
 assert sign(d,0)*sign(d,2*Q)<0
 return z
def proof(name,d,a=0,b=2*Q):
 assert sign(d,(a+b)//2)==1 and sign(d,a)>=0 and sign(d,b)>=0,(name,d)
 assert all(j<=a or i>=b for i,j in roots(d)),(name,d,roots(d))
 print(name,'OK',*d)
def check():
 z1,z2,z3=sole(J),sole(A),sole(H)
 assert z1[1]<Q//4<z2[0] and z2[1]<z3[0]
 assert sign(J,0)<0 and sign(A,0)<0 and sign(H,0)>0
 for z in (z1,z2,z3):print('zero',mp.nstr(lam(z[0]),30))
 for i,j in ((1,2),(1,3),(2,2),(2,3),(3,3)):proof(f'P{i}{j}',P(i,j))
 proof('2B>A',2*B-A,z2[0])
 end=z2[1]
 a,b,c=P(2,2),P(2,3),P(3,3)
 for name,d in [('12>=22',P(1,2)-a),('13>=23',P(1,3)-b),('22>=23',a-b),('23>=33',b-c),
                ('bulk22',5*a+2*A),('bulk23',15*b+5*H+6*A),('bulk33',15*c+10*H+6*A),
                ('two0',2*a+A),('two1',H+2*b+A),('two2',2*H+2*c+A)]:
  proof(name,d,0,end)
 for name,e in [('one1',H+b),('one2',2*H+c)]:
  proof(name+' left',e-a,0,z1[1])
  proof(name+' right',e+A,z1[0],end)
 for i,j in ((1,2),(1,3),(1,4),(2,4)):
  k=(i==1)+(i<=2 and j>=3)
  proof('cut'+str((i,j)),p(i,j)-k*p(2,3))
 for name,d in [('leaf13',p(1,3)-p(1,2)-p(2,3)),('leaf14',p(1,4)-p(1,2)-p(2,3)),
    ('24>=23',p(2,4)-p(2,3)),('24>=34',p(2,4)-p(3,4)),('L>=2p34',L-2*p(3,4)),
    ('B>=C',L+p(2,3)+p(3,4)-p(2,4)),('A>=C',L+p(3,4)-p(2,4))]:
  proof(name,d)
if __name__=='__main__':check()

if __name__=='__main__':
 d=v+2*y+4*t-8*u
 (z,)=roots(d)
 assert sign(d,0)<0 and sign(d,2*Q)>0 and sole(H)[1]<z[0]
 assert -10004*Q**2 < 10000*(z[0]**2-2*Q**2) and 10000*(z[1]**2-2*Q**2)<-10003*Q**2
 print('top family unique root',mp.nstr(lam(z[0]),25))
