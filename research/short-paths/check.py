"""Exact arithmetic for the short-path comparison."""
if not __debug__:
    raise RuntimeError("Enable assertions")

from fractions import Fraction as Q
from math import factorial
def V(x): return 1+3*x*(x+1)
B=2**16
R=64*B
M=B*B
# exp upper for 0<x<1 is 1/(1-x), exp(-x) lower 1-x.
f=lambda k: Q(B,B-k)
e63=sum(Q(63**i,factorial(i)) for i in range(100))
assert 2+6*V(3)<256 and 256*V(4)*f(4) < 2**14
assert 6*(f(8)-Q(B-8,B))< Q(102,B)
assert 6*f(3)*(f(1)-1) < Q('6.1')/B
assert (102+Q('6.1')*f(42)*V(45)/3)/B < Q(7,32)
assert f(42)*V(42)/2**18 < Q(1,32)
assert V(B)>3*M
assert V(R+8)/e63 < Q(M,100)
assert 6*V(R+8)/e63*V(R+4)/M < Q(1,2**20)
assert (Q('.99')/2**18-Q(1,2**20))>Q(1,2**19)
assert Q(1,2**19)-Q(2**15,2**59)>Q(1,2**20)
c=Q('6.63')
k=44**2
assert 2*2050*(1+2/(k*(c-1)))<4110
assert 2*Q(2049,1024)*(1+12/(k*c))*(1+2*c/(k*(c-1)**2)) < Q('4.02')
print('transport audit PASS')
assert Q(1,9)+2*Q(4,9)==1
for t0, div in [(32,2),(256,32)]:
 for j in range(4):
  t=t0*2**j
  n=650 if t==32 else t*t//div
  if div==2:
   n_min=V(7*t//8-3)//3 - 1
   if t==32: assert V(25)>=650*3 and Q(V(25),3)>650
   else: assert n_min>=n
  if div==32:
   assert V(t//4-3)//3-1 >= n
  assert (7*2**120*(t//32)**10)**31 < 3**(4*n)
assert 18*128*3*(7*Q(3,2)+1)<2**17
assert 3*(V(3*R)+V(64)*Q(256,255))<2**60
print('ambiguity audit PASS')
L=2*(R+100)
N=4*(L+1)**2
b=76050
assert L==8388808 and 4*(b-1)**3<25*(L+1)**2<=4*b**3
assert N<2**49 and 49*N<2**55
assert 12*b+300==912900 and (2**8*2**55).bit_length()+912900<913000
print('residual exponent audit PASS')

# The quadratic bounds for n hold on the whole half-lines.
assert Q(7,8)-Q(3,64) >= Q(13,16)
assert Q(13,16)**2-Q(1,64**2)>Q(1,2)
assert Q(1,4)-Q(4,256) >= Q(15,64)
assert Q(15,64)**2-Q(1,256**2)>Q(1,32)
assert 3**(12*650)>2**(31*10)
assert 128//16-3 > 4
assert 32+2*R+4<3*R and R-58>=63*B
assert 2*L**2<2**49 and 100*49*N+49 < 2**70
assert 2**20*(1+512)*2+1 < 2**32
assert 4110 + Q("4.02")*2**32 < 2**40
print("PASS scale induction and retention constants")
