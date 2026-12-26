"""Build the extension against a prepared pinned Kagome checkout, leaving it untouched."""
from pathlib import Path
import hashlib, os, subprocess, sys, tempfile

root=Path(__file__).resolve().parent.parent
with_witnesses = len(sys.argv)==3 and sys.argv[2]=='--with-witnesses'
if len(sys.argv)!=2 and not with_witnesses:
    raise SystemExit('usage: python3 tools/physics.py /path/to/kagome-plateau/lean [--with-witnesses]')
up=Path(sys.argv[1]).resolve()
def run(args,where,env=None):
    subprocess.run(args,cwd=where,env=env,check=True)
def check_source():
    files=(root/'records/upstream-sources.sha256').read_text().splitlines()
    for entry in files:
        h,name=entry.split('  ')
        if hashlib.sha256((up/name).read_bytes()).hexdigest()!=h:
            raise SystemExit(f'upstream source mismatch: {name}')
    if (root/'lean-toolchain').read_bytes()!=(up/'lean-toolchain').read_bytes():
        raise SystemExit('toolchain mismatch')
    print('Verified 156 upstream Lean modules, toolchain and Lake configuration.',flush=True)
check_source()
lib=Path('.lake/build/lib/lean/Kagome')
if not (up/lib/'Variational/Transfer.olean').is_file():
    raise SystemExit('First run lake build Kagome.Variational.Transfer in the upstream lean directory.')
if not (root/lib/'Certificate/PacketPairs.olean').is_file():
    raise SystemExit('First build the standalone core.')
out=subprocess.check_output(['lake','env','printenv','LEAN_PATH'],cwd=up,text=True).strip()
deps=[str((up/p).resolve()) for p in out.split(os.pathsep) if p]
env=os.environ.copy()
env.setdefault('LEAN_NUM_THREADS','2')
stage_root=root/'.lake/overlay'
stage_root.mkdir(parents=True,exist_ok=True)
# Lean resolves a whole namespace under its first match on LEAN_PATH.
# Merge just the needed directories in a separate tree, without copying sources.
stage=Path(tempfile.mkdtemp(prefix='check-',dir=stage_root))
dest=stage/'Kagome'
(dest/'Endpoint').mkdir(parents=True)
for p in (up/lib).iterdir():
    if p.name not in ('Certificate','Fixed','Endpoint'):
        (dest/p.name).symlink_to(p,target_is_directory=p.is_dir())
for n in ('Certificate','Fixed'):
    (dest/n).symlink_to(root/lib/n,target_is_directory=True)
env['LEAN_PATH']=os.pathsep.join([str(stage),str(root/lib.parent)]+deps)
modules=['Rate','Stitch','Physical','Density','Embed','Localization','Convergence','Bounds','Periodic','Results',
         'LocalSpinMap','Opening','LocalSpinGram','LocalSpin','LocalSpinBudgets',
         'OpeningWinners','LocalSpinOpening','OpeningOffsets','OpeningTests',
         'OpeningGeometry','OpeningPair','Limit','FromRows',
         'CellEnergySlice','CellEnergyTrace','CellEnergy','CellGeometry',
         'CellReturn','CellArray','TwoSided',
         'RingGeometry','RingGeometryFaces','RingGeometrySector','RingGeometryCost',
         'TileLabels','TileLabelsNorm','TileLocal','TileLocalBlocks','TileMasks','TileWave',
         'TileSumDefs','TileSumIndex','TileSumAlign','TileSumBilinear','TileSum',
         'TileDiagLocal','TileDiagPacked','TileDiag','TileJoin','TilePacket','TileExpand',
         'TileNorm','TileAction','TileBilinear','TileBilinearBlocks','TileVectorBlocks',
         'TileEnergy','Realize']
for name in modules:
    print('Checking Kagome.Endpoint.'+name,flush=True)
    run(['lean','-o',str(dest/'Endpoint'/(name+'.olean')),'Kagome/Endpoint/'+name+'.lean'],
        root/'physics',env)
run(['lean','Audit.lean'],root/'physics',env)
run(['lean','LimitAudit.lean'],root/'physics',env)
run(['lean','RateAudit.lean'],root/'physics',env)
run(['lean','PacketAudit.lean'],root/'physics',env)
print('All physics modules and the kernel audits passed.',flush=True)
if with_witnesses:
    evaluated=root/lib.parent/'evaluations'
    if not (evaluated/'Results.olean').is_file():
        raise SystemExit('First run bash tools/evaluate.sh for the optional witness audit.')
    (stage/'evaluations').symlink_to(evaluated,target_is_directory=True)
    print('Checking the separate kernel-checked numerical theorems.',flush=True)
    for audit in ('TriangleProof','MobileProof','WitnessAudit'):
        print('Checking '+audit,flush=True)
        run(['lean',audit+'.lean'],root/'physics',env)
    print('Witness audit passed.',flush=True)
