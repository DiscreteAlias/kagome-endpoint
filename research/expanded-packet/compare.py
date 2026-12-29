from fractions import Fraction as f
from pathlib import Path
if not __debug__:raise RuntimeError('Enable assertions')
U=f(554530308640414106860,4354528122459928705173)
data=Path(__file__).with_name('result').read_text().splitlines()
assert data.pop(0)=='rows 1765390'
D={};N={}
for line in data:
    c,*r=line.split()
    if c=='D':
        j,v=map(int,r)
        assert j not in D and v>0
        D[j]=v
    else:
        assert c=='N'
        a,b,x,y,v=map(int,r)
        assert (a,b,x,y) not in N and abs(a-b)<=1 and a in D and b in D
        N[a,b,x,y]=v
assert set(D)==set(range(1,8))
assert all(N[b,a,-x,-y]==v for (a,b,x,y),v in N.items())
W=f(sum(N.values()),2*sum(D.values()))
print('single packet',W,float(W),'improvement',float(U-W))
def phase(x,y,t):
    if t<0:y,t=-y,-t
    g=(f(1),f(0))
    for _ in range(t):
        a,b=g
        g=a*x-b*y,b*x+a*y
    return g
def cosine(x,y):
    a,b=phase(f(1048575,1048577),f(2048,1048577),x)
    c,d=phase(f(65535,65537),f(512,65537),y)
    return a*c-b*d
def front(t,R=None,r=None,at=False):
    # Sum both packet transitions. The spectator must fit on both sides
    # of the matrix element, hence the maximum of the two moving counts.
    n=sum(z*w for a,z in D.items()for b,w in D.items()if a+b<=t)
    p=f(0)
    for (a,b,x,y),v in N.items():
        z=sum(w for c,w in D.items() if c+max(a,b)<=t)
        c=cosine(x,y) if at else f(1)
        # Only negative terms need a lower bound on the cosine.
        if r and v<0:c-=r*r*(abs(x)+abs(y))**2/2
        h=f(max(0,R-abs(x))*max(0,R-abs(y)),R*R)if R else f(1)
        p+=v*z*(1+c)*h
    return p/(2*n)
assert W==f(158005315187393265766,1250000000057496319383)<U
assert U-W>f('0.00094141954')
D9=f(158005336202092174582,1249999961059161656391)
assert W<D9<f('0.12640428')
records=[]
for line in Path(__file__).with_name("tori").read_text().splitlines():
    tokens=line.split()
    assert tokens[::2]==['L','diameter','words','skipped','N','D720720','pairs','positive','negative']
    L,diameter,size,skipped,n,d,pairs,pos,neg=map(int,tokens[1::2])
    records.append(L)
    assert diameter==8 and size==1765390 and skipped==0 and d>0
    assert sum(D.values())+pos+neg==f(d,720720)
    if L==9:
        assert (pairs,pos,neg)==(159,143504701966656,-221501371292640)
        assert f(n*720720,2*d)==D9
    else:
        assert pairs==pos==neg==0 and n==sum(N.values())
        assert f(n*720720,2*d)==W
assert records==[9,12,15,18,21,24]
print("PASS periodic trials including L=9",D9,float(D9))
assert 1048575**2+2048**2==1048577**2
assert 65535**2+512**2==65537**2
for t in range(5,11):
    B=front(t,2**16,at=True)
    print("Through",t,"off-axis energy",float(B),"difference from old shift",float(B-2*U))
V=front(9,2**16,at=True)
assert f('.253497634924')<V<f('.253497634925')
assert 2*U-V>f('.00119370845') and V>2*W
B=front(9,2**16,r=f(1,25))
assert B<f('.25449')<2*U
print("PASS nine marks, exact off-axis energy",V)
print("PASS square of half-width .04, energy upper bound",B,float(B))
# Verify a strict improvement even over W on the same plane word set.
s=f(1,2**24)
weights={j:1+s*(j==5) for j in D}
D1=sum(z*weights[j]**2 for j,z in D.items())
N1=sum(z*weights[a]*weights[b] for (a,b,x,y),z in N.items())
assert W-N1/(2*D1)>f(7,10**17)
print("PASS strict one-excess decrease from a single mark-count reweighting")

# At t=14 all count pairs are allowed. At zero momentum the two equal
# contributions cancel the 2 in the doubled-Hamiltonian convention.
side=2**64
assert all(max(abs(x),abs(y))<side for a,b,x,y in N)
Nbox=sum(v*weights[a]*weights[b]*(side-abs(x))*(side-abs(y))
         for (a,b,x,y),v in N.items())
assert N1/D1 <= Nbox/(D1*side**2) < 2*W
print("PASS fourteen marks at zero momentum for the reweighted packets")
