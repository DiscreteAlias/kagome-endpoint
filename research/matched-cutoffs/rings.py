import numpy as np
masks=[[j for j in range(64) if j.bit_count()==a] for a in range(7)]
v=np.array([1,-1,1,-1,1,-1])
V1=np.array([[1,-1,1,-1,1,-1],[1]*6,[2,1,-1,-2,-1,1],[0,1,1,0,-1,-1],[2,-1,-1,2,-1,-1],[0,1,-1,0,1,-1]]).T
def modes(a,ref=False):
    if a==1:return V1[:,0 if ref else 1:]
    return np.eye(len(masks[a]),dtype='int64')
def ring(a):
    H=np.zeros((len(masks[a]),)*2,dtype='int64')
    for i,t in enumerate(masks[a]):
        for j in range(6):
            side=(1<<j)|(1<<((j+1)%6))
            n=(side&t).bit_count()
            H[i,i]+=n*n
            if n==1:H[i,masks[a].index(t^side)]+=1
    return H
def face(n,h):
    s=(1<<h)|(1<<((h+1)%6))
    return np.diag([1+2*(s&t).bit_count() for t in masks[n]])
def lower(n,h):
    s=(1<<h)|(1<<((h+1)%6))
    return np.array([[int((u^d) in (1<<h,1<<((h+1)%6))) for u in masks[n]] for d in masks[n-1]], dtype='int64')
def single(a):
    X=modes(a)
    return X.T@ring(a)@X, (X*X).sum(axis=0)
def pair(total,phase=0):
    # Direct pair with two marks, one edge, total particles, matrix and couplings to one site.
    h=phase
    k=(phase+3)%6
    blocks={};i=0
    for m in [0,1]:
      for l in range(7):
        r=total-m-l
        if r<0 or r>6:continue
        a,b=modes(l,m),modes(r,m)
        j=i+a.shape[1]*b.shape[1]
        blocks[l,r,m]=(slice(i,j),a,b)
        i=j
    B=np.zeros((i,i),dtype='int64')
    D=np.zeros(i,dtype='int64')
    if 1<=total<=7:
        z=total-1
        X=modes(z)
        E=np.zeros((2,i,X.shape[1]),dtype='int64')
    for (l,r,m),(p,a,b) in blocks.items():
        da=a.T@a;db=b.T@b
        A=a.T@(ring(l)+m*face(l,h))@a
        C=b.T@(ring(r)+m*face(r,k))@b
        D[p]=np.kron(da.diagonal(),db.diagonal())
        B[p,p]=np.kron(A,db)+np.kron(da,C)
        if m:
          if 1<=total<=7 and z:
            if r==1:E[0,p]=np.kron(a.T@lower(z,h)@X, b.T@v[:,None])
            if l==1:E[1,p]=np.kron(a.T@v[:,None], b.T@lower(z,k)@X)
          continue
        if l:
            t,c,d=blocks[l-1,r,1]
            B[t,p]=np.kron(c.T@lower(l,h)@a,d.T@b)
            B[p,t]=B[t,p].T
        if r:
            t,c,d=blocks[l,r-1,1]
            B[t,p]=np.kron(c.T@a,d.T@lower(r,k)@b)
            B[p,t]=B[t,p].T
    return B,D,(E if 1<=total<=7 else None)
