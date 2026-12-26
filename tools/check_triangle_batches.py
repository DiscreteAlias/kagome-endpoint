"""Check the coverage and file digests in the retained triangle audit."""
import csv
import hashlib
from pathlib import Path
import re
from tempfile import TemporaryDirectory
from partition import partition

root=Path(__file__).resolve().parents[1]
gen=root/'reflection/generated'
logs=root/'research/logs'

def need(test, message):
    if not test:
        raise SystemExit('Triangle evidence mismatch in '+str(message))

def generate_inputs():
    import subprocess,sys
    if not (gen/'TriangleGrouped.lean').exists() or not (gen/'Triangle.modules').exists():
        subprocess.run([sys.executable,'-B','tools/kernel.py','triangle','--stage','prepare'],cwd=root,check=True)

def compare():
    generate_inputs()
    with (logs/'TriangleBatches.csv').open() as f:
        records=list(csv.DictReader(f))
    names=[f'TriangleSrc00Part{i}' for i in range(40)]+[f'TriangleGroupedPart{i}' for i in range(53)]
    need([r['module'] for r in records]==names,'module enumeration')
    for name,expected in [('TriangleDecoderBatches',names[:40]),('TriangleContractionBatches',names[40:])]:
        ok=re.findall(r'\bPASS (\w+Part\d+) ',(logs/(name+'.log')).read_text())
        need(sorted(ok)==sorted(expected),name)
    with TemporaryDirectory() as temp:
        parts=Path(temp)
        partition(gen,parts,'triangle')
        for record in records:
            name=record['module']
            path=parts/(name+'.lean')
            need(hashlib.sha256(path.read_bytes()).hexdigest()==record['lean_source_sha256'],path.name)
    def count(start,stop,key):
        return sum(int(r[key]) for r in records[start:stop])
    need(count(0,40,'input_rows')==10026,'row count')
    need(count(0,40,'events')==count(40,None,'events')==40390,'event count')
    for k,n in [('segments',157),('groups',10665),('ordered_pairs',626446)]:
        need(count(40,None,k)==n,k)
    print('Matched all 93 triangle batch sources and recorded coverage of 10,026 rows, 40,390 events and 626,446 ordered pairs.')

if __name__=='__main__':compare()

