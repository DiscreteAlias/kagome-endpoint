"""Partition the canonical mobile key route into 16,384-lane Lean proofs.

Run from the Lean project root. The existing source and destination are
copied verbatim in 64-block groups. The six outer switch levels of the
existing Net are sliced by column. All remaining switch steps are retained
in their original row subtrees. Lean proves every permutation and checks
the supplied boundaries between the layers.

The emitted Kagome.Certificate.CanonicalMobileRoute has the original public
route and ascending statements. It is an alternative build input for the
private build directory used by tools/kernel.py. The large original
transcript stays in place for tools/check_keys.py.
"""
import argparse
from pathlib import Path
import re
import sys

WIDTH = 64
ROWS = 64
W = 125
N = 256
SETTINGS = """
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 1000000000
set_option Elab.async false

namespace Kagome.Certificate.Packed
open Fast

"""
END = '\nend Kagome.Certificate.Packed\n'
HEAD = re.compile(r'\(\.split (\d+) (0x[0-9a-f]+) (0x[0-9a-f]+)\s+')
SPREAD = tuple(sum(((1 << W)-1) << (i*W) for i in range(8) if (s>>i)&1)
               .to_bytes(W, 'little') for s in range(256))


def content(path, text):
    path.parent.mkdir(parents=True,exist_ok=True)
    if not path.exists() or path.read_text()!=text:
        path.write_text(text)


def exchange(data, start, h, selectors):
    raw = selectors.to_bytes(h*32,'little')
    for i in range(h):
        bits=raw[32*i:32*(i+1)]
        mask=int.from_bytes(b''.join(map(SPREAD.__getitem__,bits)),'little')
        a,b=start+i,start+i+h
        d=(data[a]^data[b]) & mask
        data[a]^=d
        data[b]^=d


def decompose(net, a, b):
    # Walk the old Net once. Preserve exact subterms below the cut.
    paths=[]
    pos=0

    def visit(off, count):
        nonlocal pos
        while net[pos].isspace():
            pos+=1
        start=pos
        if count==1:
            if not net.startswith('(.leaf [',pos):
                raise ValueError(f"Invalid leaf at {pos}")
            pos=net.index('])',pos)+2
            return
        match=HEAD.match(net,pos)
        if not match or int(match[1])*2 != count:
            raise ValueError(f"Invalid split at {pos}")
        pos=match.end()
        half=count//2
        if count>WIDTH:
            pre,post=int(match[2],0),int(match[3],0)
            exchange(a,off,half,pre)
            exchange(b,off,half,post)
        low=visit(off,half)
        high=visit(off+half,half)
        if net[pos]!=')':
            raise ValueError(f"Invalid close at {pos}")
        pos+=1
        if count==WIDTH:
            paths.append(net[start:pos])
        elif count>WIDTH:
            return count//WIDTH,pre,post,low,high

    tree=visit(0,len(a))
    if net[pos:].strip() or len(paths)!=ROWS:
        raise ValueError("Unconsumed switch transcript")
    return tree,paths


def partition_keys(root, parts):
    if not __debug__:
        raise ValueError("Run without -O")
    root=Path(root).resolve()
    parts=Path(parts).resolve()
    original=root/'Kagome/Certificate/CanonicalMobileRoute.lean'
    if parts==root:
        raise ValueError("Use a separate parts directory")
    sys.path.insert(0,str(root/'tools'))
    from network.grid_route import _upper,_join,_append

    src=original.read_text()
    def load(side):
        s=src.split('mobileKeyRoute'+side+' : List Nat := [',1)[1].split(']',1)[0]
        v=[int(x.strip(),0) for x in s.split(',')]
        assert len(v)==ROWS*WIDTH and max(v).bit_length()<=W*N
        return v

    inputs=[load('Src'),load('Dst')]
    mid=[v.copy() for v in inputs]
    net=src.split('mobileKeyRouteNet : Net := ',1)[1].split('theorem ',1)[0]
    tree,paths=decompose(net,*mid)
    modules=[]

    def emit(name,imports,text):
        header=''.join(f'import {i}\n' for i in imports)
        content(parts/(name.replace('.','/')+'.lean'),header+SETTINGS+text+END)
        modules.append(name)
        return name

    sets=['Src','A','B','Dst']
    spans=[inputs[0],mid[0],mid[1],inputs[1]]
    data,tests=[],[]
    for i,path in enumerate(paths):
        q=f'mobileKeyR{i}'
        defs=''
        for suffix,blocks in zip(sets,spans):
            raw=',\n  '.join(hex(x) for x in blocks[i*WIDTH:i*WIDTH+WIDTH])
            defs+=f'noncomputable def {q}{suffix} : List Nat := [{raw}]\n\n'
        data.append(emit(f'MobileKeyData{i}',['Grid'],defs))
        tests.append(emit(f'MobileKeyRow{i}',data[-1:],f'''
noncomputable def {q}Net : Net := {path}
theorem {q}Ok : RowPerm 125 256 {q}A {q}B :=
  certify 125 256 {q}Net {q}A {q}B (by decide +kernel)
'''))
    root_defs=''
    for suffix in sets:
        refs=[f'mobileKeyR{i}{suffix}' for i in range(ROWS)]
        root_defs+=f'noncomputable def mobileKeyRoute{suffix} : List Nat := '+_append(refs)+'\n'
    joined=emit('MobileKeyData',data,root_defs)
    layers=''
    for side,(x,y) in enumerate([('Src','A'),('Dst','B')]):
        srcname='mobileKeyRoute'+x
        dstname='mobileKeyRoute'+y
        columns=[]
        for j in range(WIDTH):
            q=f'mobileKeyC{side}_{j}'
            net=_upper(tree,side,j,1,N,N*WIDTH)
            args=f'{ROWS} {WIDTH} {j} 1'
            tests.append(emit(f'MobileKeyCol{side}_{j}',[joined],f'''
noncomputable def {q}Net : Net := {net}
theorem {q}Ok : ColumnPerm 125 256 {args} {srcname} {dstname} :=
  certify 125 256 {q}Net (columns {args} {srcname}).flatten
    (columns {args} {dstname}).flatten (by decide +kernel)
'''))
            columns.append(q+'Ok')
        layers+=f'''
theorem mobileKeyLayer{side} :
    (decodeBlocks 125 256 {srcname}).Perm (decodeBlocks 125 256 {dstname}) :=
  ColumnPerm.finish {_join(columns)} (by decide +kernel) (by decide +kernel)
'''
    rowproofs=_join([f'mobileKeyR{i}Ok' for i in range(ROWS)])
    emit('MobileKeyLayers',tests,layers+f'''
theorem mobileKeyMiddle :
    (decodeBlocks 125 256 mobileKeyRouteA).Perm (decodeBlocks 125 256 mobileKeyRouteB) :=
  {rowproofs}

theorem mobileKeyRoute :
    (decodeBlocks 125 256 mobileKeyRouteSrc).Perm (decodeBlocks 125 256 mobileKeyRouteDst) :=
  mobileKeyLayer0.trans (mobileKeyMiddle.trans mobileKeyLayer1.symm)

#print axioms mobileKeyRoute
''')
    emit('MobileKeyAscending',['Kagome.Certificate.CanonicalAsc',joined],'''
theorem mobile_ascending : ascending 125 256 600000 mobileKeyRouteDst = true :=
  by decide +kernel

#print axioms mobile_ascending
''')
    emit('Kagome.Certificate.CanonicalMobileRoute',['MobileKeyLayers','MobileKeyAscending'],'')
    content(parts/'MobileKeys.modules','\n'.join(modules)+'\n')
    print(f"Generated {len(modules)} modules for 1,048,576 key lanes, 16,384 lanes per switch proof.",flush=True)


if __name__=='__main__':
    cli=argparse.ArgumentParser(description=__doc__)
    cli.add_argument('--root',type=Path,default=Path.cwd())
    cli.add_argument('--parts',type=Path)
    args=cli.parse_args()
    partition_keys(args.root,args.parts or args.root/'.lake/kernel-audit/parts')
