import gzip,sys

def read(src):
    with gzip.open(src,'rt') as inp:
        for s in inp:
            c,*t=map(int,s.split())
            assert 0<abs(c)<=1000000 and len(t)%3==0 and 0<len(t)<=24
            packed=abs(c)+(int(c<0)<<20)
            factor=1
            for k in range(0,len(t),3):
                x,y,j=t[k:k+3]
                assert 0<=x<=4 and -4<=y<=4 and 0<j<=66
                z=((9*x+y+4)<<7)+j
                packed+=z<<(21+13*(k//3))
                factor*=6 if j>=64 or j==2 else 12 if j in (4,16) else 4 if j in (8,32) else 1
            assert packed<2**125
            mass=factor * 6**(8-len(t)//3)//36
            yield packed,mass*c*c

def block(rows):
    return hex(sum(w<<(125*i) for i,(w,d) in enumerate(rows)))

def term(rows):
    q,r=divmod(len(rows),16)
    words=',\n    '.join(block(rows[16*i:16*(i+1)]) for i in range(q))
    return f'⟨[\n    {words}],\n    {block(rows[q*16:])}, {r}⟩'
from pathlib import Path
import hashlib

pins={
'triangle':('a6dd23b277b50bdf60a469252fc2de18897c31373ab7961910ac888545a07cf4',10026,1166637505392),
'mobile':('a4b5b4bd9afd863f96c563cd35d06e869f9ad8244af340161eec27264793a461',600000,46655963626839540)}
directory=Path('Kagome/Certificate/Data')
directory.mkdir(parents=True,exist_ok=True)
header="""set_option maxRecDepth 16384
set_option maxHeartbeats 250000000
set_option Elab.async false
namespace Kagome.Certificate.Packed
"""
footer='end Kagome.Certificate.Packed\n'
def emit(tag):
    path=Path('data',tag+'.txt.gz')
    digest,n,d=pins[tag]
    if hashlib.sha256(path.read_bytes()).hexdigest()!=digest: raise ValueError('data digest')
    rows=list(read(path))
    assert len(rows)==n and sum(v for w,v in rows)==d
    names=[]
    step=10000 if tag=='mobile' else 10026
    for i,a in enumerate(range(0,len(rows),step)):
        r=rows[a:a+step]
        name=f'{tag}{i:02d}'
        tot=sum(v for w,v in r)
        src='import Kagome.Certificate.Collection\n\n'+header+f'''
def {name} : Tree := .leaf {term(r)}

theorem {name}_checked : Verified {name} {len(r)} {tot} := by
  constructor <;> decide +kernel

'''+footer
        (directory/(name.capitalize()+'.lean')).write_text(src)
        names.append((name,len(r),tot))
    src=''.join(f'import Kagome.Certificate.Data.{name.capitalize()}\n' for name,_,_ in names)
    src+='\n'+header+'\n'
    z=0
    while len(names)>1:
        level=[]
        for i in range(0,len(names)-1,2):
            a,l,v=names[i];b,k,w=names[i+1]; z+=1
            node=f'{tag}Node{z}'
            src+=f'def {node} : Tree := .append {a} {b}\n'
            src+=f'theorem {node}_checked : Verified {node} {l+k} {v+w} :=\n  {a}_checked.join {b}_checked\n\n'
            level.append((node,l+k,v+w))
        names=level+([names[-1]] if len(names)%2 else [])
    a,_,_=names[0]
    src+=f'def {tag} : Tree := {a}\ntheorem {tag}_checked : Verified {tag} {n} {d} := {a}_checked\n\n'+footer
    (directory/(tag.capitalize()+'.lean')).write_text(src)
    print(tag,n,d)
if __name__=='__main__':
    for tag in sys.argv[1:] or ('triangle','mobile'): emit(tag)
