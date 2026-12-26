"""Partition large, independent proof terms into resumable Lean modules.

Each part contains the original proof, including its kernel reduction. The
final theorem imports the parts, so an omitted or failed part cannot be used.
"""
from pathlib import Path
import re

NS = 'namespace Kagome.Certificate.Fast\n'
END = '\nend Kagome.Certificate.Fast\n'


def write(root, name, text):
    file=root/(name+'.lean')
    if not file.is_file() or file.read_text()!=text:
        file.write_text(text)


def chunks(root, name, text, group, chunk_size):
    # split strictly on declaration boundaries
    pieces = re.split(group,text)
    if len(pieces)<2:
        raise ValueError(f'no groups in {name}')
    common=pieces[0]
    result=[]
    for i in range(1,len(pieces),chunk_size):
        part=name+'Part'+str((i-1)//chunk_size)
        write(root,part,common+''.join(pieces[i:i+chunk_size])+END)
        result.append(part)
    return result


def imports(names):
    return ''.join('import '+x+'\n' for x in names)


def split_source(src, dst, name):
    raw=(src/(name+'.lean')).read_text()
    body,proof=raw.split('\ntheorem '+name[0].lower()+name[1:].split('Src')[0]+'EventsLeaf',1)
    leaf=name[0].lower()+name[1:].split('Src')[0]+'EventsLeaf'
    parts=chunks(dst,name,body,r'(?=noncomputable def \w+Words : List Nat)',1)
    write(dst,name,imports(parts)+raw.split(NS,1)[0].split('\n\n',1)[1]+NS+'\ntheorem '+leaf+proof)
    return parts+[name]


def split_groups(src,dst,tag):
    label=tag.capitalize()
    name=label+'Grouped'
    raw=(src/(name+'.lean')).read_text()
    names,body = raw.split('noncomputable def '+tag+'Seg0P',1)
    work,joins=body.split('noncomputable def '+tag+'Join0P',1)
    literals=label+'LaneData'
    write(dst,literals,names.removeprefix('import Deliver\n')+END)
    settings=raw.split(NS,1)[0].split('\n\n',1)[1]+NS
    work=imports([literals])+settings+'noncomputable def '+tag+'Seg0P'+work
    parts=chunks(dst,name,work,r'(?=noncomputable def \w+Seg\d+P :)',3)
    # Reproduce the three methods used in the recorded triangle audit.
    # All return the very same Segment statement. Parts 0..3 use the original.
    for i,part in enumerate(parts[4:],4):
        path=dst/(part+'.lean')
        vector = 15 <= i <= 25 or 31 <= i <= 40
        method = 'Linear.checkedSegment' if vector else 'Linear.fastSegment'
        support = 'VectorFinish' if vector else 'SignProof'
        write(dst,part,imports([support])+path.read_text().replace('  segment ','  '+method+' '))
    write(dst,name,imports(['Deliver']+parts)+settings+'noncomputable def '+tag+'Join0P'+joins)
    return [literals]+parts+[name]


def partition(src,dst,tag):
    dst.mkdir(exist_ok=True,parents=True)
    cap=tag.capitalize()
    modules=(src/(cap+'.modules')).read_text().splitlines()
    for name in modules:
        if re.fullmatch(cap+r'Src\d+',name):
            split_source(src,dst,name)
    if tag=='mobile':
        mobile_groups(src,dst)
    else:
        split_groups(src,dst,tag)

def mobile_groups(src, dst):
    """Keep only a group's own 256-block chunks in each leaf module.

    Partition the original balanced binary join tree at powers of 16.
    The final theorem is unchanged. Imports are derived from the two
    children of each join, including the odd group carried to each level.
    """
    from collections import defaultdict
    source=src/'MobileGrouped.lean'
    start='set_option autoImplicit false\nset_option maxRecDepth 100000\n' \
          'set_option maxHeartbeats 250000000\nset_option Elab.async false\n'+NS
    lane_re=re.compile(r'noncomputable def mobileLit(\d+) : Nat := mobileEventsDstB(\d+)\[(\d+)\]!')
    head_re=re.compile(r'noncomputable def mobile(Seg|Join)(\d+)P : Nat := ')
    children_re=re.compile(r'(mobile(?:Seg|Join)\d+)P \+ (mobile(?:Seg|Join)\d+)P\s*$')
    lane_indices=defaultdict(list)
    modules=defaultdict(list)
    deps=defaultdict(set)
    spans={}
    segs=joins=0
    with source.open() as f:
        for line in f:
            m=lane_re.match(line)
            if m:
                i,block,slot=map(int,m.groups())
                if i!=16*block+slot or not 0<=slot<16:
                    raise ValueError('Unexpected lane literal')
                lane_indices[i//256].append(line)
                continue
            if line.startswith('noncomputable def mobileTotal :'):
                final=line+f.read()
                break
            m=head_re.match(line)
            if not m:continue
            kind,i=m.group(1),int(m.group(2))
            ref='mobile'+kind+str(i)
            decl=next(f)
            proof=next(f)
            if not decl.startswith('theorem '+ref+' : Segment '):
                raise ValueError('Missing segment type for '+ref)
            if kind=='Seg':
                if i!=segs or not proof.startswith('  segment '):
                    raise ValueError('Invalid segment '+ref)
                left=right=i
                mod='MobileGroupedPart'+str(i//16)
                deps[mod].add('Mixed')
                for lit in set(re.findall(r'mobileLit(\d+)',decl)):
                    deps[mod].add('MobileLaneData'+str(int(lit)//256))
                proof=proof.replace('  segment ', '  Linear.Mixed.checkedSegment ',1)
                segs+=1
            else:
                if i!=joins:raise ValueError('Invalid join index')
                h=children_re.search(line)
                if not h:raise ValueError('Invalid join '+ref)
                left,middle,a=spans.pop(h.group(1))
                next_left,right,b=spans.pop(h.group(2))
                if middle+1!=next_left:raise ValueError('Nonconsecutive operands')
                if a==b:
                    mod=a
                else:
                    size=16
                    while left//size!=right//size:size*=16
                    mod=f'MobileGroupedBranch{size}At{left//size}'
                    deps[mod].update({a,b}-{mod})
                joins+=1
            spans[ref]=(left,right,mod)
            modules[mod].append('\n'+line+decl+proof+'\n')
        else:
            raise ValueError('Missing grouped conclusion')
    if len(spans)!=1 or joins+1!=segs:raise ValueError('Incomplete join tree')
    r,(left,right,last)=next(iter(spans.items()))
    if left!=0 or right!=segs-1 or 'Segment.deliver '+r+' ' not in final:
        raise ValueError('Invalid root segment')
    for k,lines in lane_indices.items():
        write(dst,'MobileLaneData'+str(k),imports(['MobileDstChunk'+str(k)])+
              start+''.join(lines)+END)
    for mod,body in modules.items():
        write(dst,mod,imports(sorted(deps[mod]))+start+''.join(body)+END)
    write(dst,'MobileGrouped',imports(['Deliver','MobileDst',last])+start+final)
    return segs,joins,len(modules),len(lane_indices)


