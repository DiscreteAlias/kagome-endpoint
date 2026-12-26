"""Materialize the five integer columns. The CLI itself checks the saved table."""
from pathlib import Path
text = '''import Kagome.Certificate.Contraction

/-! Displacements in the two coarse axes, and the five columns in CLI order. -/
namespace Kagome.Certificate.Shifts

'''
for name in ("triangle", "mobile"):
    log=Path(f"records/contract-{name}.log").read_text().splitlines()
    rows=[]
    for line in log:
        if line.startswith('shift '):
            dx,dy,*cols=line.split()[1:]
            assert len(cols)==5
            rows.append(f'(⟨{dx}, {dy}⟩, ⟨{", ".join(cols)}⟩)')
    assert len(rows)==(7 if name=='triangle' else 13)
    text+=f'def {name} : List (Pos × Columns) := [\n  '+',\n  '.join(rows)+']\n\n'
text+='end Kagome.Certificate.Shifts\n'
Path('Kagome/Certificate/ShiftData.lean').write_text(text)
