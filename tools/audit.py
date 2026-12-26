"""Check saved kernel and physics reports, fresh logs, or early components."""
from pathlib import Path
import re,sys
root=Path(__file__).resolve().parent.parent
std={"propext","Classical.choice","Quot.sound"}
def need(ok,what):
    if not ok: raise SystemExit('Audit failure: '+str(what))
args=sys.argv[1:]
full=args!=['--components']
if not full:
    logs=sorted((root/'research/logs').glob('*.log'))
elif not args:
    logs=[root/'records/kernel'/name for name in ('replay.log','columns.log','full-physics.log')]
    print('Checking saved kernel and physics reports.')
else:
    need(len(args)==3,'use no arguments, --components, or replay.log columns.log full-physics.log')
    logs=[Path(s) for s in args]
seen=set()
for path in logs:
    s=path.read_text()
    need(not re.search(r'error(?:\([^)]*\))?:|sorryAx|uses .sorry.|Lean\.(?:trustCompiler|ofReduce)',s),path)
    for name,group in re.findall(r"'([^']+)' (?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)",s):
        deps={v.strip() for v in group.split(',') if v.strip()}
        need(deps<=std,(name,deps-std))
        seen.add(name)
def check(names,prefix='Kagome.Certificate.'):
    for n in names.split():
        need(prefix+n in seen,'missing '+prefix+n)
check('Packed.triangle_canonical Packed.triangle_unique Evaluated.triangle_rows Evaluated.triangle_from_segments')
check('Fast.channels Fast.mat_cycle Fast.mat_create Fast.mat_radial Fast.triangleEventsPerm Fast.Probe.first_block')
check('Fast.assemble Fast.triangle_digits Fast.mobile_digits Fast.triangleSeg0 Fast.mobileSeg0 Exterior.check_iff_formula')
check('Fast.Quick.source Fast.triangleEventsAligned Fast.triangleEventsSorted Fast.triangle_grouped')
check('Evaluated.triangle_result Evaluated.triangle_exact Evaluated.triangle_formula Evaluated.triangle_exteriors')
check('Evaluated.triangle_quotient Evaluated.triangle_packet_iff')
check('Fast.mobileFirst2048 Fast.mobileEventsRow0Ok Fast.mobileJoin13705 Packed.mobileKeyR0Ok Fast.Linear.Mixed.checkedSegment')
if full:
    check('Fast.mobileEventsAligned Fast.mobileEventsSorted Fast.mobile_grouped')
    check('Evaluated.mobile_result Evaluated.mobile_exact Evaluated.mobile_quotient Evaluated.mobile_packet_iff')
    a,b,c=[p.read_text() for p in logs]
    for witness in ('triangle','mobile'):
        need(witness+' decoded rows match gzip input byte for byte' in a,'missing '+witness+' input audit')
    need('Both complete witness certificates and packet identities passed kernel replay.' in b,'missing complete evaluation')
    need('Witness audit passed.' in c,'missing physics audit')
    mods={p.stem for p in (root/'physics/Kagome/Endpoint').glob('*.lean')}
    built=re.findall(r'^Checking Kagome\.Endpoint\.(\w+)$',c,re.M)
    need(mods==set(built) and len(mods)==len(built),'physics module coverage')
    check('mobile_rows triangle_formula mobile_formula triangle_exteriors mobile_exteriors triangle_closed mobile_closed triangle_blocks mobile_blocks triangle_pair_polynomial mobile_pair_polynomial mobile_pair_crossing','Kagome.Certificate.Evaluated.')
    check('physical_opening fixed_excess_lower fixed_excess_limit heisenberg_limit CellEnergy.split CellGeometry.partition CellReturn.inward reverse_cells eventual_split fixed_excess_rate heisenberg_rate Tile.realize Tile.patch Tile.norm_exact Tile.energy_exact','Kagome.Endpoint.')
    check('triangle_state triangle_upper triangle_xxz mobile_state mobile_xxz mobile_upper mobile_fixed mobile_eventually triangle_cutoff mobile_short mobile_cutoff mobile_threshold','Kagome.Endpoint.Witness.')
    for source in [root/'Audit.lean',*(root/'physics').glob('*.lean'),*(root/'evaluations').glob('*.lean')]:
        for name in re.findall(r'^#print axioms (\S+)',source.read_text(),re.M):
            need(name in seen or any(s.endswith('.'+name) for s in seen),'missing '+name)
else:
    print('Checked only the early component reports. Omit --components for both full certificates and the physics audit.')
sources=[*root.glob('*.lean')]
for d in ['Kagome','physics','evaluations','reflection']:
    sources.extend((root/d).rglob('*.lean'))
for source in sources:
    with source.open() as f:
        for line in f:
            if re.search(r'\b(?:sorry|admit|sorryAx|native_decide|trustCompiler|ofReduce\w*)\b|^\s*axiom\s',line):
                raise SystemExit('Review '+str(source)+' '+line[:110])
print(len(sources),'Lean files scanned,',len(seen),'recorded declarations use only standard axioms.')
