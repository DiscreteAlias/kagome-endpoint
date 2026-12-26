"""Build both certificates with the Lean kernel in parallel waves."""
import argparse, hashlib, json, os, re, shutil, subprocess, sys, time
from collections import Counter
from concurrent.futures import ThreadPoolExecutor, wait, FIRST_COMPLETED
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
os.chdir(ROOT)
LIB = Path('.lake/build/lib/lean')
WORK = Path('.lake/parallel')
REPORT = WORK / 'reports'
PLAN = WORK / 'plan.json'
GEN = WORK / 'generated'
JOBS = int(os.environ.get('KERNEL_JOBS', '3'))
COUNT = 20
C = 'Kagome.Certificate.'
ROOTS = ['evaluations.Results', 'evaluations.TriangleAudit', 'evaluations.MobileBatchAudit',
         'evaluations.ComponentAudit', 'MobileSample', 'TriangleSample', 'MaskTests',
         'CheckTriangleNetwork', C+'CanonicalTests', 'Audit', 'Kagome']
VERSION = '797c613eb9b6d4ec95db23e3e00af9ac6657f24b'
STANDARD = {'propext', 'Classical.choice', 'Quot.sound'}
REV = os.environ.get('GITHUB_SHA', 'local')
RUN = os.environ.get('GITHUB_RUN_ID', 'local')


def require(p, message):
    if not p:
        raise RuntimeError(message)


def sha(f):
    h = hashlib.sha256()
    with f.open('rb') as r:
        for block in iter(lambda: r.read(1 << 20), b''):
            h.update(block)
    return h.hexdigest()


def toolchain():
    ver = subprocess.check_output(['lean', '--version'], text=True).strip()
    require(VERSION in ver and 'version 4.24.0' in ver, ver)
    return ver


def owned(node):
    # Keep each original block and its 20 proof batches together.
    a = re.fullmatch(r'Kagome\.Certificate\.(?:(?:Data|Checks|Diagonal)\.|Canonical)Mobile(\d\d)', node)
    if not a:
        a = re.fullmatch(r'MobileSrc(\d\d)(?:Data|Part\d+)?', node)
    if a:
        return 'rows-'+str(int(a[1]) % COUNT)
    a = re.fullmatch(r'Mobile(GridData|GridRow|KeyData|KeyRow|DstChunk|LaneData)(\d+)',node)
    if a:
        offset = dict(GridData=0, GridRow=0, KeyData=5, KeyRow=5, DstChunk=10, LaneData=10)
        return 'rows-'+str((int(a[2])+offset[a[1]]) % COUNT)
    a = re.fullmatch(r'Mobile(Grid|Key)Col(\d+)_(\d+)',node)
    if a:
        return 'pairs-'+str((int(a[3])+int(a[2])*4+(8 if a[1]=='Key' else 0)) % COUNT)
    a = re.fullmatch(r'(?:MobileGrouped|TriangleGrouped)Part(\d+)',node)
    if a:
        return 'pairs-'+str(int(a[1]) % COUNT)
    a = re.fullmatch(r'TriangleSrc00Part(\d+)',node)
    if a:
        return 'rows-'+str(int(a[1]) % COUNT)
    return None


def stages(g):
    result = {x: owned(x) for x in g}
    def assign(x, label):
        if result[x]:
            return
        result[x] = label
        for a in g[x]:
            assign(a, label)
    for label, stage in [('rows-', 'prepare'), ('pairs-', 'bridge')]:
        for x in g:
            if (result[x] or '').startswith(label):
                for y in g[x]:
                    assign(y, stage)
    for x in g:
        assign(x, 'join')
    order = ['prepare', 'rows', 'bridge', 'pairs', 'join']
    for x in g:
        for y in g[x]:
            a, b = result[x], result[y]
            require(a == b or order.index(a.split('-')[0]) > order.index(b.split('-')[0]),
                    ('misplaced dependency', x,a,y,b))
    return result



def generate():
    sys.argv = ['kernel.py','all','--fast-literals']
    import kernel as k
    from layer_route import prepare_layers
    for tag in ('triangle','mobile'):
        k.generate(tag)
    prepare_layers(k.GEN, k.PART)
    tracked = {line[66:] for line in Path('SHA256SUMS').read_text().splitlines()}
    specs = {}
    def visit(x):
        if x in specs:
            return
        root, f = k.locate(x)
        deps = [y for y in k.imports(f) if y.split('.')[0] not in ('Init','Std','Lean')]
        where = f.relative_to(ROOT)
        # Generated canonical routes also live under Kagome/Certificate.
        # A fresh worker has only the tracked tree and the wave archive.
        if where.as_posix() not in tracked or root in (k.GEN, k.PART, k.CACHE/'numerals'):
            where = GEN/(x.replace('.','/')+'.lean')
            where.parent.mkdir(parents=True, exist_ok=True)
            shutil.copyfile(f, where)
        specs[x] = dict(src=where.as_posix(), hash=sha(where), deps=deps)
        for y in deps:
            visit(y)
    for x in ROOTS:
        visit(x)
    owner = stages({x:r['deps'] for x,r in specs.items()})
    for x,r in specs.items():
        r['owner'] = owner[x]
    print('Modules',len(specs),sorted(Counter(owner.values()).items()),flush=True)
    PLAN.write_text(json.dumps(dict(revision=REV, run=RUN, toolchain=toolchain(), modules=specs),
                               sort_keys=True, indent=1))


def obj(x):
    return LIB / (x.replace('.', '/')+'.olean')


def receipt(x):
    return REPORT / (x+'.json')


def logfile(x):
    return REPORT / (x+'.log')


def check_log(x, text):
    require(not re.search(r'error(?:\([^)]*\))?:|sorryAx|uses .sorry.|Lean\.(?:ofReduce|trustCompiler)', text), x)
    for group in re.findall(r'depends on axioms:\s*\[([^]]*)\]',text):
        require(set(map(str.strip,group.split(','))) <= STANDARD, (x, group))


def proof(x, r, stamp):
    src = Path(r['src'])
    require(sha(src)==r['hash'], 'source mismatch '+x)
    root = next((a for a in (GEN,Path('reflection'),Path('.'))
                 if a/(x.replace('.','/')+'.lean') == src), None)
    require(root is not None, ('module mismatch', x, src))
    out = obj(x).resolve()
    out.parent.mkdir(parents=True, exist_ok=True)
    start = time.monotonic()
    print(f'Checking {x}', flush=True)
    with logfile(x).open('w') as log:
        child = subprocess.run(['lean','-s262144','-j1','-o',out,src.relative_to(root)], cwd=root,
                               env={**os.environ, 'LEAN_PATH':str(LIB.resolve()), 'LEAN_NUM_THREADS':'1'},
                               stdout=log, stderr=subprocess.STDOUT)
    text = logfile(x).read_text()
    if text:
        print(text[:6000],flush=True)
    child.check_returncode()
    check_log(x,text)
    receipt(x).write_text(json.dumps(dict(plan=stamp,name=x,owner=r['owner'],source=r['hash'],
        object=sha(out),log=sha(logfile(x)),seconds=round(time.monotonic()-start,3)),sort_keys=True))
    print(f'Passed {x} {time.monotonic()-start:.2f} s', flush=True)


def verify(x, r, stamp):
    b = json.loads(receipt(x).read_text())
    require((b['plan'],b['name'],b['owner'],b['source'],b['object'],b['log']) ==
            (stamp,x,r['owner'],r['hash'],sha(obj(x)),sha(logfile(x))), 'object mismatch '+x)
    check_log(x,logfile(x).read_text())


def closure(nodes,specs):
    seen = set()
    def add(x):
        if x in seen:
            return
        seen.add(x)
        for y in specs[x]['deps']:
            add(y)
    for x in nodes:
        add(x)
    return seen


def compile_part(specs, stamp, task):
    tasks = {x for x,r in specs.items() if r['owner']==task}
    require(tasks, 'unknown or empty phase '+task)
    done = closure(tasks,specs) - tasks
    for x in sorted(done):
        verify(x,specs[x],stamp)
    todo = set(tasks)
    active = {}
    with ThreadPoolExecutor(max_workers=JOBS) as pool:
        while todo or active:
            ready = sorted((x for x in todo if set(specs[x]['deps']) <= done),
                           key=lambda x:(-int('Data' in x),-int('GridRow' in x),x))
            for x in ready[:JOBS-len(active)]:
                todo.remove(x)
                active[pool.submit(proof,x,specs[x],stamp)] = x
            require(active,('no ready module',sorted(todo)[:5]))
            for f in wait(active,return_when=FIRST_COMPLETED).done:
                f.result()
                done.add(active.pop(f))
    print('Verified',len(tasks),'modules in',task,flush=True)


def save(specs, task):
    files = [PLAN]
    # Merge the first wave in bridge and the second in join. Each worker
    # exports just the files it owns, plus fresh checksums for those objects.
    for x,r in specs.items():
        owner = r['owner']
        if owner==task or (task=='bridge' and owner.split('-')[0] in ('prepare','rows')) or task=='join':
            files.extend([obj(x),receipt(x),logfile(x)])
        if task=='prepare' or (task=='bridge' and owner.split('-')[0] in ('pairs','join')):
            if Path(r['src']).is_relative_to(GEN):
                files.append(Path(r['src']))
    if task not in ('prepare','bridge','join'):
        files.remove(PLAN)
    if task in ('prepare','bridge'):
        # Check the exact archive inventory, including generated source files
        # required only by the last job, before spending time on the wave.
        tracked = {line[66:] for line in Path('SHA256SUMS').read_text().splitlines()}
        available = tracked | {f.as_posix() for f in files}
        targets = {'rows','bridge','pairs','join'} if task=='prepare' else {'pairs','join'}
        for x,r in specs.items():
            if r['owner'].split('-')[0] in targets:
                require(r['src'] in available, 'missing source for next job '+x)
    index = WORK/'files.txt'
    index.write_text(''.join(str(p)+'\n' for p in files))
    subprocess.run(['tar','--use-compress-program=zstd -3 -T2','-cf',task+'.tar.zst','-T',index],check=True)


def finish(specs,stamp):
    for x in sorted(specs):
        verify(x,specs[x],stamp)
    require({x.stem for x in REPORT.glob('*.json')}==set(specs),'receipt coverage')
    source = WORK/'FinalCheck.lean'
    names = ['Fast.'+s for t in ['triangle','mobile'] for s in
             [t+'EventsAligned',t+'EventsSorted',t+'_grouped']]
    for t in ['triangle','mobile']:
        names.extend('Evaluated.'+t+'_'+n for n in
          ['rows','result','formula','exteriors','exact','quotient','packet_iff','closed','three','blocks','pair_polynomial'])
    names.extend(['Evaluated.mobile_pair_crossing','Packed.mobile_valid','mobile_columns'])
    source.write_text('import evaluations.Results\nopen Kagome.Certificate\n'+
        ''.join('#print axioms '+s+'\n' for s in names)+
        '#check Evaluated.mobile_quotient\n#check Evaluated.mobile_packet_iff\n#check Evaluated.mobile_exact\n')
    p = subprocess.run(['lean','-j1','-s262144',source],env={**os.environ,'LEAN_PATH':str(LIB.resolve())},
                       stdout=subprocess.PIPE,stderr=subprocess.STDOUT,text=True)
    print(p.stdout)
    p.check_returncode()
    check_log('FinalCheck',p.stdout)
    for n in names:
        require("'Kagome.Certificate."+n+"' depends on axioms:" in p.stdout or
                "'Kagome.Certificate."+n+"' does not depend on any axioms" in p.stdout,n)
    (WORK/'FinalCheck.log').write_text(p.stdout)
    text = ''.join(logfile(x).read_text()+'\n' for x in sorted(specs))+p.stdout
    Path('columns.log').write_text(text+'\nBoth complete witness certificates and packet identities passed kernel replay.\n')
    print('Verified every object and',len(names),'fresh declarations from',len(specs),'modules.')


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('task')
    args=parser.parse_args()
    REPORT.mkdir(exist_ok=True,parents=True)
    if args.task=='prepare':
        generate()
    plan=json.loads(PLAN.read_text())
    require((plan['revision'],plan['run'],plan['toolchain'])==(REV,RUN,toolchain()),'wrong run or toolchain')
    specs=plan['modules']
    stamp=sha(PLAN)
    compile_part(specs,stamp,args.task)
    if args.task=='join':
        finish(specs,stamp)
    save(specs,args.task)


if __name__=='__main__':
    main()

