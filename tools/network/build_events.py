"""Generate the canonical event sources and sorted destination declarations."""
import argparse
import re
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0,str(HERE.parent))
import events
from network.route import pack, list_lit, certificate
from network.align import _one,_merge
from network.grid_route import grid_files

OUT = HERE
W, N = 192, 256
END = '\nend Kagome.Certificate.Fast\n'


def header(*imports):
    return ''.join(f'import {p}\n' for p in imports) + '''
set_option maxRecDepth 200000
set_option maxHeartbeats 1000000000
set_option Elab.async false
namespace Kagome.Certificate.Fast

'''


def write(name,text):
    (OUT/f'{name}.lean').write_text(text+END)


def destination(tag, dst):
    mod, name = tag.capitalize()+'Dst', tag+'EventsDst'
    xs = pack(dst,W,N)
    data = header('Switch')
    refs,imports = [],[]
    for i in range(0,len(xs),16):
        ref = name+f'B{i//16}'
        refs.append((ref,''))
        data += f'noncomputable def {ref} : List Nat := {list_lit(xs[i:i+16])}\n'
        if tag=='mobile' and ((i+16)%256==0 or i+16 >= len(xs)):
            imports.append(mod+f'Chunk{i//256}')
            write(imports[-1],data)
            data = header('Switch')
    if imports:
        data = header(*imports)
    expr,_ = _merge(refs)
    write(mod, data+f'\nnoncomputable def {name} : List Nat := {expr}\n')
    return imports+[mod]


def rows(tag):
    return events.rows(tag,base=HERE.parents[1])


def sorted_codes(xs):
    good = sorted(x for x in xs if x)
    print('nonzero',len(good),'total',len(xs),flush=True)
    return good+[0]*(len(xs)-len(good))


def sources(tag, group=16, size=None):
    it = rows(tag)
    label, name = tag.capitalize(), tag+'Events'
    codes, leaves, imports = [], [], []
    for i in range(1 if tag=='triangle' else 60):
        f = 'Quick.solve'
        fragment, xs, leaf = _one(lambda _:next(it),f,tag,i,name,W,N,group)
        mod = f'{label}Src{i:02}'
        leafimports = ['QuickBase',f'Kagome.Certificate.Data.{label}{i:02}']
        pat = r"noncomputable def [^ ]+Codes : List Nat := [^\n]*(?:(?:\n  [0-9a-fx]+,?)+\]?)?"
        chunks = re.findall(pat,fragment)
        if len(chunks) < 2:
            raise ValueError("Failed to isolate event source definitions")
        write(mod+'Data',header('Switch')+'\n'.join(chunks))
        hdr = header(*leafimports,mod+'Data')
        write(mod,hdr+re.sub(pat,'',fragment))
        imports.append(mod)
        leaves.append(leaf)
        codes.extend(xs)
    assert next(it,None) is None
    src,proof = _merge(leaves)
    size = size or (1 << (len(codes)-1).bit_length())
    if size < len(codes) or size%N or size & (size-1):
        raise ValueError('Invalid requested event stream size')
    pad = size-len(codes)
    codes.extend([0]*pad)
    write(label+'SrcData',header(*(m+'Data' for m in imports))+f'''
noncomputable def {name}Src : List Nat :=
  {src} ++ List.replicate {pad//N} 0

''')
    write(label+'Src',header('Quick','evaluations.Rows'+label,label+'SrcData',*imports)+f'''
theorem {name}Aligned : Packed.{tag}.rows.flatMap codes =
    (decodeBlocks {W} {N} {name}Src).filter (· != 0) := by
  rw [Quick.source Evaluated.{tag}_rows.valid]
  exact Linked.finish {proof} {pad//N}

#print axioms {name}Aligned
''')
    return codes


def simple_route(tag, src, dst):
    name, label = tag+'Events', tag.capitalize()
    text = certificate(src, dst, w=W,n=N,name=name+'Perm',left=name+'Src',right=name+'Dst')
    text = text.replace('def '+name+'PermNet', 'noncomputable def '+name+'PermNet')
    write(label+'Network', header('Network',label+'SrcData',label+'Dst') + text)


def joined(tag):
    label,name = tag.capitalize(),tag+'Events'
    write(label+'Events',header(label+'Src',label+'Network')+f'''
theorem {name}Sorted : (Packed.{tag}.rows.flatMap codes).Perm
    ((decodeBlocks {W} {N} {name}Dst).filter (· != 0)) := by
  rw [{name}Aligned]
  exact {name}Perm.filter (· != 0)

#print axioms {name}Sorted
''')


def generate(tag, group=None, budget=65536):
    group = group or (16 if tag == "triangle" else 32)
    label = tag.capitalize()
    count = 1 if tag == 'triangle' else 60
    src = sources(tag,group=group)
    dst = sorted_codes(src)
    source_parts = [label+f'Src{i:02}' for i in range(count)]
    mods = [m+'Data' for m in source_parts] + [label+'SrcData']
    mods.extend(destination(tag,dst))
    if len(src) <= budget:
        simple_route(tag,src,dst)
        mods.append(label+'Network')
    else:
        mods.extend(grid_files(OUT,src,dst,W,N,budget,label,tag+'Events',
                               label+'SrcData',label+'Dst'))
    joined(tag)
    mods.extend(source_parts+[label+'Src',label+'Events'])
    (OUT/(label+'.modules')).write_text('\n'.join(mods)+'\n')
    print('Generated',len(mods),'Lean modules',flush=True)


if __name__=='__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('tag',choices=['triangle','mobile'])
    parser.add_argument('--group',type=int,default=None,help='16-row words per source equality')
    parser.add_argument('--budget',type=int,default=65536,help='maximum lanes per switch proof')
    parser.add_argument('--out',type=Path,default=HERE,help='generated Lean directory')
    opts = parser.parse_args()
    OUT=opts.out.resolve()
    OUT.mkdir(parents=True,exist_ok=True)
    generate(opts.tag,group=opts.group,budget=opts.budget)
