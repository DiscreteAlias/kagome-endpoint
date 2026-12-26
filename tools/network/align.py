"""Generate exact event stream proofs against the original Packed.Tree leaves."""
from pathlib import Path
import re
from .route import pack, list_lit

DATA = Path(__file__).resolve().parents[2] / 'Kagome/Certificate/Data'


def _merge(pairs):
    """Balanced join matching the original literal tree."""
    while len(pairs) > 1:
        level = []
        for (a,l),(b,r) in zip(pairs[::2],pairs[1::2]):
            level.append((f'({a} ++ {b})',f'({l}.join {r})'))
        pairs = level + ([pairs[-1]] if len(pairs)%2 else [])
    return pairs[0]


def _read(tag, i):
    text = (DATA/f'{tag.capitalize()}{i:02}.lean').read_text()
    data, end = text.split('⟨[',1)[1].split('⟩',1)[0].split(']',1)
    ws = [int(s,16) for s in re.findall(r'0x[0-9a-f]+',data)]
    tail, left = (int(s.strip(),0) for s in end.strip().strip(',').split(','))
    return ws, tail, left


def _one(callback, f, tag, i, name, w, n, group):
    ws, tail, left = _read(tag,i)
    lines, leaves, padded = [], [], []
    for pos in range(0, len(ws), group):
        xs = ws[pos:pos+group]
        k, last = (left,tail) if pos+group >= len(ws) else (0,0)
        codes = []
        for word, count in [(x,16) for x in xs] + [(last,k)]:
            for j in range(count):
                row = (word >> (125*j)) & ((1 << 125)-1)
                codes.extend(callback(row))
        if 0 in codes:
            raise ValueError('Zero is reserved for padding')
        codes.extend([0]*(-len(codes)%n))
        padded.extend(codes)
        ref = f'{name}Part{i:02}_{pos//group}'
        lines.append(f'''noncomputable def {ref}Words : List Nat := {list_lit(xs)}
noncomputable def {ref}Codes : List Nat := {list_lit(pack(codes,w,n))}
theorem {ref}Ok : Aligned {w} {n} ({f}) {ref}Words {k} 0x{last:x} {ref}Codes :=
  aligned _ _ _ _ _ _ _ (by decide +kernel)
''')
        leaves.append((ref+'Codes',ref+'Ok'))
    src,proof = _merge(leaves)
    batch = f'{name}Leaf{i:02}'
    lines.append(f'''noncomputable def {batch}Codes : List Nat := {src}
theorem {batch}Ok : Linked {w} {n} ({f}) Packed.{tag}{i:02} {batch}Codes :=
  Aligned.link Packed.{tag}{i:02} {proof} (by rfl)
''')
    return '\n'.join(lines), padded, (batch+'Codes',batch+'Ok')


def source(callback, f, tag='triangle', name='triangleEvents', w=192, n=256, group=32,
           size=None):
    """Return Lean fragment and the corresponding list of padded lane values.

    Import Align and Kagome.Certificate.Data.Triangle or Mobile, open
    Kagome.Certificate and Kagome.Certificate.Fast. The callback accepts
    a single packed 125-bit row and returns the list of its nonzero lane
    values. The fragment defines <name>Src and proves <name>Aligned.
    """
    if n <= 0 or n & (n-1) or group < 1 or tag not in ('triangle','mobile'):
        raise ValueError("Require power-of-two n and a positive group size")
    parts, codes, batches = [], [], []
    for i in range(1 if tag == 'triangle' else 60):
        text, xs, pair = _one(callback, f, tag, i, name, w, n, group)
        parts.append(text)
        batches.append(pair)
        codes.extend(xs)
    src,proof = _merge(batches)
    size = size or (1 << (max(n,len(codes))-1).bit_length())
    if size < len(codes) or size % n or size & (size-1):
        raise ValueError("Need a power-of-two lane count large enough for all chunks")
    pad = size-len(codes)
    codes.extend([0]*pad)
    parts.append(f'''noncomputable def {name}Src : List Nat :=
  {src} ++ List.replicate {pad//n} 0

theorem {name}Aligned :
    Packed.{tag}.rows.flatMap ({f}) =
      (decodeBlocks {w} {n} {name}Src).filter (· != 0) :=
  Linked.finish {proof} {pad//n}
''')
    return '\n'.join(parts),codes
