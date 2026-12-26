"""Bounded-width Lean route checks with a row-column decomposition.

Each local switch proof has at most budget lanes. Midpoints are stored once
per row. High-order switches act across rows and low-order switches within
rows. Lean checks full matrix reassembly at both ends.
"""
from pathlib import Path
from .route import _split, _route, matching, pack, list_lit


def _swap(xs, start, half, m):
    b = m.to_bytes((half+7)//8,'little')
    for i in range(half):
        if b[i//8] & (1 << (i%8)):
            z = start + i
            xs[z],xs[z+half] = xs[z+half],xs[z]


def _decompose(src,dst,budget):
    a,b = list(src),list(dst)
    rows = []

    def rec(p,off):
        if len(p) == budget:
            if not all(a[i+off] == b[j+off] for i,j in enumerate(p)):
                raise ValueError("Bad row routing")
            rows.append(p)
            return None
        pre,post,l,r = _split(p)
        h = len(l)
        _swap(a,off,h,pre)
        _swap(b,off,h,post)
        return len(p)//budget,pre,post,rec(l,off),rec(r,off+h)
    tree = rec(matching(src,dst),0)
    return a,b,tree,rows


def _upper(tree,side,offset,count,n,budget):
    if tree is None:
        if count == 1:
            return '(.leaf [])'
        sub = _upper(None,side,offset,count//2,n,budget)
        return f'(.split {count//2} 0 0 {sub} {sub})'
    rows,pre,post,l,r = tree
    k = rows//2
    m = pre if side == 0 else post
    each = (1 << (count*n))-1
    bits = sum(((m >> (budget*i + offset*n)) & each) << (i*count*n) for i in range(k))
    left = _upper(l,side,offset,count,n,budget)
    right = _upper(r,side,offset,count,n,budget)
    return f'(.split {k*count} 0x{bits:x} 0\n  {left}\n  {right})'


def _reduce(items,op):
    while len(items)>1:
        items = [op(a,b) for a,b in zip(items[::2],items[1::2])]
    return items[0]


def _append(items):
    return _reduce(items,lambda a,b:f'({a} ++ {b})')


def _join(items):
    return _reduce(items,lambda a,b:f'({a}.join {b})')


def grid_files(out,src,dst,w,n,budget,label,name,srcmod,dstmod):
    """Yield module names in dependency order while writing Lean declarations.

    Expects <name>Src and <name>Dst defined in srcmod and dstmod.
    Produces <label>Network.lean and <name>Perm.
    """
    if any(x < 1 or x & (x-1) for x in (len(src),n,budget)):
        raise ValueError("Route, block and batch sizes must be powers of two")
    G = len(src)//budget
    if not (1 <= G <= budget//n):
        raise ValueError("Use n <= budget <= N with budget^2 >= N*n")
    columns = budget//n
    strip = columns//G
    a,b,tree,ps = _decompose(src,dst,budget)
    out = Path(out)

    def emit(module,imports,text):
        s = ''.join(f'import {m}\n' for m in imports)
        s += '''
set_option maxRecDepth 200000
set_option maxHeartbeats 1000000000
set_option Elab.async false
namespace Kagome.Certificate.Fast

'''
        (out/f'{module}.lean').write_text(s+text+'\nend Kagome.Certificate.Fast\n')
        return module

    midmods,rowmods,rowproofs,arefs,brefs = [],[],[],[],[]
    for i,p in enumerate(ps):
        r = name+f'Row{i}'
        av,bv = r+'A',r+'B'
        arefs.append(av)
        brefs.append(bv)
        body = ''
        for part,xs in ((av,a),(bv,b)):
            blocks = pack(xs[i*budget:(i+1)*budget],w,n)
            body += f'noncomputable def {part} : List Nat := {list_lit(blocks)}\n\n'
        midmods.append(emit(label+f'GridData{i}',['Grid'],body))
        yield midmods[-1]
        body = f'''noncomputable def {r}Net : Net := {_route(p,n)}
theorem {r}Ok : RowPerm {w} {n} {av} {bv} :=
  certify {w} {n} {r}Net {av} {bv} (by decide +kernel)
'''
        rowmods.append(emit(label+f'GridRow{i}',midmods[-1:],body))
        rowproofs.append(r+'Ok')
        yield rowmods[-1]

    mid = label+'Mid'
    left,right = name+'MiddleA',name+'MiddleB'
    yield emit(mid,midmods,f'''noncomputable def {left} : List Nat := {_append(arefs)}
noncomputable def {right} : List Nat := {_append(brefs)}
''')

    colmods, outer = [], []
    for side,(original,centre,origmod) in enumerate(
            [(name+'Src',left,srcmod),(name+'Dst',right,dstmod)]):
        cp = name+f'C{side}'
        checks = []
        for j in range(G):
            q = cp+f'_{j}'
            args = f'{G} {columns} {j*strip} {strip}'
            net = _upper(tree,side,j*strip,strip,n,budget)
            colmods.append(emit(label+f'GridCol{side}_{j}',[mid,origmod],f'''
noncomputable def {q}In := columns {args} {original}
noncomputable def {q}Out := columns {args} {centre}
noncomputable def {q}Net : Net := {net}

theorem {q}Ok : ColumnPerm {w} {n} {args} {original} {centre} :=
  certify {w} {n} {q}Net {q}In.flatten {q}Out.flatten (by decide +kernel)
'''))
            checks.append(q+'Ok')
            yield colmods[-1]
        outer.append(f'''theorem {cp}Layer :
    (decodeBlocks {w} {n} {original}).Perm (decodeBlocks {w} {n} {centre}) :=
  ColumnPerm.finish {_join(checks)} (by decide +kernel) (by decide +kernel)
''')
    yield emit(label+'Network',rowmods+colmods,'\n'.join(outer)+f'''
theorem {name}Middle : (decodeBlocks {w} {n} {left}).Perm (decodeBlocks {w} {n} {right}) :=
  {_join(rowproofs)}

theorem {name}Perm :
    (decodeBlocks {w} {n} {name}Src).Perm (decodeBlocks {w} {n} {name}Dst) :=
  {name}C0Layer.trans ({name}Middle.trans {name}C1Layer.symm)
''')
