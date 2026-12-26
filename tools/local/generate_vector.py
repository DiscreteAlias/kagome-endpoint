"""Write the proposed sparse transposed table from FastMatrixData.lean.

The proof in VectorCases checks every value with Lean's kernel.
Pass the matrix source and the destination path explicitly.
"""
import argparse
from pathlib import Path
import re


def generate(source: Path) -> str:
    tables = [bytes.fromhex(h)[::-1] for h in re.findall(r'=> 0x([0-9a-f]+)', source.read_text())]
    assert len(tables) == 13 and all(len(x) == 4096 for x in tables)

    def matrix(c, k):
        vals = [tables[c][64*j+k]-128 for j in range(64)]
        v = sum(abs(z) << (384*j+128*(z < 0)) for j, z in enumerate(vals))
        if not v:
            return '0'
        t = (v & -v).bit_length() - 1
        return f'(Nat.shiftLeft {v >> t:#x} {t+24576*c})'

    def pack(s, k):
        if s:
            return matrix(s+6, k)
        ans = '0'
        for c in range(7):
            v = matrix(c, k)
            if v != '0':
                ans = v if ans == '0' else f'(Nat.add {ans} {v})'
        return ans

    def tree(keys):
        if len(keys) == 1:
            return f'lookup{keys[0]} a'
        i = len(keys)//2
        return f'(bif Nat.ble a {8*keys[i]-1} then {tree(keys[:i])} else {tree(keys[i:])})'

    out = '''import Wide
set_option maxRecDepth 8192
set_option maxHeartbeats 16000000
set_option Elab.async false
namespace Kagome.Certificate.Fast.Linear
'''
    for k in range(64):
        out += f'\nprivate noncomputable def lookup{k} (a : Nat) : Nat :=\n'
        for s in range(7):
            v = pack(s, k)
            if v != '0':
                out += f'  bif Nat.beq a {8*k+s} then {v} else\n'
        out += '  0\n'
    return (out + '\nnoncomputable def table (a : Nat) : Nat :=\n  ' + tree(list(range(64)))
            + '\nend Kagome.Certificate.Fast.Linear\n')


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('matrix', type=Path)
    parser.add_argument('output', type=Path)
    args = parser.parse_args()
    args.output.write_text(generate(args.matrix))
