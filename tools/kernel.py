#!/usr/bin/env python3
"""Generate and replay the finite certificates in dependency order with Lean 4.24."""
import argparse
from concurrent.futures import ThreadPoolExecutor
from functools import lru_cache
from hashlib import sha256
import os
from pathlib import Path
import re
import subprocess
import sys
from partition import partition
from key_grid import partition_keys

if not __debug__:
    sys.exit("Run Python without -O. The generator checks its own output.")
ROOT=Path(__file__).resolve().parents[1]
os.chdir(ROOT)
os.environ.setdefault('LEAN_NUM_THREADS','2')
os.environ['PYTHONDONTWRITEBYTECODE']='1'
LIB=ROOT/'.lake/build/lib/lean'
REF=ROOT/'reflection'
GEN=REF/'generated'
CACHE=ROOT/'.lake/kernel-audit'
PART=CACHE/'parts'
TOOLS=ROOT/'tools'
C='Kagome.Certificate.'
for folder in (CACHE,PART,GEN,LIB):
    folder.mkdir(exist_ok=True,parents=True)
p=argparse.ArgumentParser(description=__doc__)
p.add_argument('tag',choices=['triangle','mobile','all'],default='triangle',nargs='?')
p.add_argument('--stage',choices=['prepare','rows','sample','source','groups','complete'],default='complete')
p.add_argument('--only',action='append',metavar='MODULE',help='Check an individual module with all prerequisites. Repeat to combine modules.')
p.add_argument('--jobs',type=int,default=int(os.environ.get('CERT_JOBS','2')))
p.add_argument('--regenerate',action='store_true')
p.add_argument('--fast-literals',action='store_true',help='Elaborate generated mobile Nat literals in chunks. Original trial rows never use this mode.')
p.add_argument('--fresh',action='store_true',help='Ignore previously checked extra modules')
args=p.parse_args()
if args.jobs<1:
    p.error('--jobs must be positive')

def run(*argv):
    print('+',*argv,flush=True)
    subprocess.run(list(map(str,argv)),check=True)

def generate(tag):
    cap=tag.capitalize()
    if tag=='mobile' and args.stage=='sample':
        return
    if args.regenerate or not (ROOT/f'Kagome/Certificate/Canonical{cap}Route.lean').is_file():
        run(sys.executable,'-B','tools/canonical.py',tag,'--network','tools/network')
    if tag=='mobile' and args.stage!='groups':
        partition_keys(ROOT,PART)
    if args.stage=='rows':
        return
    plan=GEN/(cap+'.modules')
    if args.regenerate or not plan.exists() or not (GEN/(cap+'Src.lean')).exists() or \
        'Quick.source' not in (GEN/(cap+'Src.lean')).read_text() or not all(
        (GEN/(m+'.lean')).exists() for m in plan.read_text().splitlines()
    ):
        run(sys.executable,'-B','tools/network/build_events.py',tag,'--out',GEN)
    grouped=GEN/(cap+'Grouped.lean')
    if args.regenerate or not grouped.exists() or 'Segment.deliver' not in tail(grouped) or 'end Kagome.Certificate.Fast' not in tail(grouped):
        run(sys.executable,'-B','tools/local/generate_groups.py',tag)
    # The proposed total is independently compared with every displacement
    # inside Lean. A failed guard leaves the final theorem unprovable.
    expected=ROOT/f'Kagome/Certificate/Check{cap}Table.lean'
    proposal=re.search(r'def '+tag+r'Total : Nat := (0x[0-9a-f]+)',tail(grouped,1000000))
    if not proposal: raise RuntimeError('Missing proposed total')
    if expected.exists():
        assert proposal.group(1)==re.search(r'Expected : Nat := (0x[0-9a-f]+)',expected.read_text()).group(1)
    else:
        expected.write_text(f'''import Kagome.Certificate.FastFormula
import Kagome.Certificate.ShiftData
set_option maxHeartbeats 150000000
set_option maxRecDepth 16384
set_option Elab.async false
namespace Kagome.Certificate.Fast
def {tag}Expected : Nat := {proposal.group(1)}
theorem {tag}_digits : checked {tag}Expected Shifts.{tag} = true := by decide +kernel
#print axioms {tag}_digits
end Kagome.Certificate.Fast
''')
    partition(GEN,PART,tag)

def tail(path,n=1024):
    with path.open('rb') as f:
        f.seek(max(0,path.stat().st_size-n))
        return f.read().decode('utf8',errors='ignore')

HEX=re.compile(r'(?<!\w)0x[0-9a-fA-F]{512,}(?!\w)')

def proposed(path):
    # This is restricted to the untrusted numerical proposals. Never rewrite a
    # declaration in Kagome, the trusted input, or the final theorem sources.
    content=path.read_text()
    text,n=HEX.subn(r'(packedHex \g<0>)',content)
    return 'import PackedLiteral\n'+text if n else None

@lru_cache(maxsize=None)
def locate(mod):
    name=mod.replace('.','/')+'.lean'
    for root in (PART,GEN,REF,ROOT):
        path=root/name
        if not path.is_file():
            continue
        if args.fast_literals and root in (PART,GEN) and mod.startswith('Mobile'):
            optim=proposed(path)
            if optim is not None:
                store=CACHE/'numerals'
                store.mkdir(parents=True,exist_ok=True)
                out=store/name
                if not out.exists() or out.read_text()!=optim:out.write_text(optim)
                return store,out
        return root,path
    raise RuntimeError('Missing Lean source '+name)

def imports(path):
    with path.open() as f:
        for line in f:
            if line.startswith('import '):
                yield line[7:].strip()
            elif line.strip():
                break

def olean(mod):return LIB/(mod.replace('.','/')+'.olean')
def log(mod):return CACHE/(mod+'.log')
def stamp(mod):return CACHE/(mod+'.sha256')

def custom(mod):
    if mod=='Std' or mod.startswith(('Std.','Lean.','Init.')): return False
    if not mod.startswith('Kagome.'): return True
    return mod.startswith(tuple(C+x for x in ('Canonical','ExteriorConverse','Fast','CheckTriangleTable','CheckMobileTable')))

def plan(targets):
    graph,base={},set()
    def visit(m):
        if not custom(m):
            if m.startswith('Kagome.'):base.add(m)
            return
        if m in graph:return
        deps=set(imports(locate(m)[1]))
        graph[m]=deps
        for d in sorted(deps): visit(d)
    for goal in targets:visit(goal)
    return graph,base

def levels(graph):
    remaining=set(graph)
    while remaining:
        ready=sorted(m for m in remaining if graph[m].isdisjoint(remaining))
        if not ready: raise RuntimeError('Cyclic import')
        yield ready
        remaining.difference_update(ready)

@lru_cache(maxsize=None)
def digest(path):
    h=sha256()
    with path.open('rb') as f:
        for chunk in iter(lambda:f.read(1<<20),b''):h.update(chunk)
    return h.hexdigest()

def audit(text):
    if re.search(r'error(?:\([^)]*\))?:|sorryAx|uses .sorry.|Lean\.(?:ofReduce|trustCompiler)',text):
        raise RuntimeError('Proof error or compiler dependency')
    for group in re.findall(r'depends on axioms:\s*\[([^]]*)\]',text):
        if set(map(str.strip,group.split(',')))-{'propext','Classical.choice','Quot.sound'}:
            raise RuntimeError('Unexpected axioms '+group)

def build(m,graph,ver):
    base,path=locate(m)
    out=olean(m)
    out.parent.mkdir(parents=True,exist_ok=True)
    key=[ver,digest(path)]
    for d in sorted(graph[m]):
        if d in graph: key.append(stamp(d).read_text())
        elif d.startswith('Kagome.'): key.append(digest(olean(d)))
    fingerprint=sha256('|'.join(key).encode()).hexdigest()
    if not args.fresh and all(x.exists() for x in (stamp(m),out,log(m))):
        if stamp(m).read_text()==fingerprint+' '+digest(out):
            report=log(m).read_text()
            audit(report)
            if report:print(report,flush=True)
            print('Reusing checked',m,flush=True)
            return
    stamp(m).unlink(missing_ok=True)
    print('Checking',m,flush=True)
    with log(m).open('w') as f:
        check=subprocess.run(['lean','-s262144','-o',out,path.relative_to(base)],cwd=base,
            env={**os.environ,'LEAN_PATH':str(LIB)},stdout=f,stderr=subprocess.STDOUT)
    output=log(m).read_text()
    if output:print(output,flush=True)
    check.check_returncode()
    audit(output)
    digest.cache_clear()
    stamp(m).write_text(fingerprint+' '+digest(out))

def replay(targets):
    graph,base=plan(targets)
    print(len(graph),'extra modules and',len(base),'Lake targets',flush=True)
    if args.stage=='prepare':
        print('Prepared',sum(map(len,levels(graph))),'modules. No Lean proof was checked in this mode.')
        return
    ver=subprocess.check_output(['lean','--version'],text=True).strip()
    print(ver,flush=True)
    if 'version 4.24.0' not in ver: raise RuntimeError('Wrong Lean toolchain')
    # Materialize the big input in bounded batches before the aggregate import.
    if any(m.endswith('.Mobile') for m in base):
        for i in range(0,60,args.jobs):
            run('lake','build',*(C+f'{part}.Mobile{j:02}' for j in range(i,min(i+args.jobs,60))
                                   for part in ['Checks','Diagonal']))
    if base:
        run('lake','build',*sorted(base))
    with ThreadPoolExecutor(max_workers=args.jobs) as workers:
        for group in levels(graph):
            list(workers.map(lambda m:build(m,graph,ver),group))
    for target in targets:
        required=[]
        if target in ('TriangleEvents','MobileEvents'):
            required=[target[0].lower()+target[1:]+'Sorted']
        if target in ('TriangleGrouped','MobileGrouped'):
            required=[target[:-7].lower()+'_grouped']
        if target=='evaluations.MobileBatchAudit':
            required=['mobileFirst2048','mobileKeyR0Ok','mobileEventsRow0Ok','mobileJoin13705','Linear.Mixed.checkedSegment']
        if target=='MobilePrefixLink':
            required=['mobileFirst512']
        if target in ('evaluations.PairsTriangle','evaluations.PairsMobile'):
            tag=target.split('Pairs')[-1].lower()
            required=[tag+'_'+s for s in ('result','formula','exteriors','exact','packet_iff','quotient')]
        output=log(target).read_text()
        for theorem in required:
            if not re.search(r'\.'+re.escape(theorem)+r"'.*depends on axioms",output):
                raise RuntimeError('Missing axiom report for '+theorem)
        print('Passed',target)

def main():
    tags=['triangle','mobile'] if args.tag=='all' else [args.tag]
    if args.only and (len(tags)!=1 or args.stage not in {'prepare','complete'}):
        p.error('--only requires a single witness and no stage other than prepare')
    for tag in tags:
        cap=tag.capitalize()
        generate(tag)
        if args.only:
            roots=[cap+'Events',cap+'Grouped','evaluations.Pairs'+cap]
            if tag=='triangle':
                roots.append('evaluations.TriangleAudit')
            else:
                roots.append('evaluations.MobileBatchAudit')
            # Validate requested names before creating the optional numerical
            # overlays. This avoids writing unrelated modules for a small job.
            saved=args.fast_literals
            args.fast_literals=False
            graph,_=plan(roots)
            args.fast_literals=saved
            locate.cache_clear()
            if unknown:=set(args.only)-graph.keys():
                p.error('Outside this witness dependency graph: '+', '.join(sorted(unknown)))
            replay(args.only)
            continue
        if args.stage=='groups':
            replay([cap+'Grouped'])
            continue
        if args.stage=='source':
            replay([cap+'Events'])
            continue
        if tag=='mobile' and args.stage=='sample':
            replay(['MobilePrefixLink','MobileSample',C+'CheckMobileTable','evaluations.PacketBounds'])
            continue
        targets=[C+'CanonicalTests',C+'ExteriorConverse','evaluations.Rows'+cap]
        if args.stage!='rows':
            targets+=['Quick','evaluations.PacketBounds','evaluations.Finish'+cap]
            if tag=="triangle": targets+=["evaluations.ComponentAudit","TriangleSample","MaskTests","CheckTriangleNetwork"]
            else: targets+=["MobileSample"]
            if args.stage!='sample':
                targets+=['evaluations.Pairs'+cap]
                if tag=='triangle':
                    targets+=['evaluations.TriangleAudit']
                else:
                    targets+=['evaluations.MobileBatchAudit']
        replay(targets)
    if len(tags)==2 and args.stage=='complete':
        # Both replayable reports precede the joint downstream audit.
        run('lake','build','Kagome.Certificate.PacketPairs','Kagome.Certificate.LocalElements',
            'Kagome.Certificate.DiagonalResult')
        result=LIB/'evaluations/Results.olean'
        l=log('evaluations.Results')
        with l.open('w') as f:
            x=subprocess.run(['lean','-s262144','-o',result,'evaluations/Results.lean'],
                stdout=f,stderr=subprocess.STDOUT,env={**os.environ,'LEAN_PATH':str(LIB)})
        s=l.read_text()
        print(s)
        x.check_returncode()
        audit(s)
        for name in ('triangle_closed','mobile_closed','mobile_pair_crossing'):
            if not re.search(r'\.'+name+r"'.*depends on axioms",s): raise RuntimeError('Missing '+name)
        print('Both complete witness certificates and packet identities passed kernel replay.')

if __name__=='__main__': main()
