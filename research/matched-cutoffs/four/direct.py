from itertools import combinations
import numpy as np
def form(d,n):
    masks=[z for z in range(64*64) if z.bit_count()==n and (z>>6)&~d==0]
    loc={z:i for i,z in enumerate(masks)}
    H=np.zeros((len(masks),)*2,dtype=np.int64)
    for i,z in enumerate(masks):
        for j in range(6):
            face=[1<<j,1<<((j+1)%6),64<<j]
            H[i,i]+=((z&sum(face)).bit_count())**2
            for a,b in combinations(face,2):
                if bool(z&a)==bool(z&b): continue
                if z^a^b in loc: H[i,loc[z^a^b]]+=1
    return H,np.diag([2*n-2-(z>>6).bit_count() for z in masks])

if __name__=='__main__':
    from continuum import positive
    for d in [3,5,9]:
        for n in range(2,9):
            A,B=form(d,n)
            positive(25*A-4*B)
        print("PASS direct star, two allowed sides, mask",d,"floor 4/25 per excess")
