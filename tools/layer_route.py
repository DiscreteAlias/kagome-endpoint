"""Repack each mobile Beneš routing proposal as a sequence of whole-row switches.

Use prepare_layers(k.GEN, k.PART) after k.generate('mobile') and before
locating dependencies. The resulting modules retain their names and theorem
statements. A faulty selector conversion cannot establish a false permutation.
Lean checks every mask and compares every destination lane.
"""
from functools import lru_cache
from pathlib import Path
import re


def layers(net, n, blocks):
    """Combine switches at a common depth in disjoint subtrees.

    Leaves may omit any identity layer. Assigning the remaining distances
    greedily keeps each leaf's original order.
    """
    if min(n, blocks) < 1 or n & (n-1) or blocks & (blocks-1):
        raise ValueError("Expected positive powers of two")
    tokens = iter(re.findall(r'\.split|\.leaf|0x[0-9a-f]+|[0-9]+|\S', net))
    top = (n*blocks).bit_length()-2
    distances = [1 << i for i in range(top, -1, -1)] + [1 << i for i in range(1, top+1)]
    settings = [0]*len(distances)

    def expect(token):
        if next(tokens, None) != token:
            raise ValueError(f"Invalid routing transcript, expected {token!r}")

    def visit(depth, offset, length):
        expect('(')
        if length > n:
            expect('.split')
            h = int(next(tokens))*n
            if 2*h != length or h != distances[depth]:
                raise ValueError("Invalid network width")
            before, after = int(next(tokens), 0), int(next(tokens), 0)
            if before.bit_length() > h or after.bit_length() > h:
                raise ValueError("Oversized selector")
            settings[depth] |= before << offset
            settings[-depth-1] |= after << offset
            visit(depth+1, offset, h)
            visit(depth+1, offset+h, h)
        else:
            expect('.leaf')
            expect('[')
            token = next(tokens)
            stop = len(settings) - depth
            while token != ']':
                if token != '(':
                    raise ValueError("Invalid switch tuple")
                d = int(next(tokens))
                expect(',')
                s = int(next(tokens), 0)
                expect(')')
                if s.bit_length() > n-d or s & (s >> d):
                    raise ValueError("Overlapping or out-of-bounds switch")
                depth = distances.index(d, depth, stop)
                settings[depth] |= s << offset
                depth += 1
                token = next(tokens)
                if token == ',':
                    token = next(tokens)
        expect(')')

    visit(0, 0, n*blocks)
    if next(tokens, None) is not None:
        raise ValueError("Unexpected trailing network data")
    return [(d, s) for d, s in zip(distances, settings) if s]


@lru_cache(maxsize=None)
def _spread_table(u):
    return tuple(sum(((b >> i) & 1) << (u*i) for i in range(8)).to_bytes(u, 'little')
                 for b in range(256))


def flags(w, lanes, moves):
    """Transpose compact bit planes into byte-aligned per-lane flags."""
    u = max(1, (len(moves)+7)//8)*8
    if u > w or lanes % 8:
        raise ValueError("Unsupported flag dimensions")
    table = _spread_table(u)
    out = 0
    for i, (_, s) in enumerate(moves):
        raw = b''.join(map(table.__getitem__, s.to_bytes(lanes//8, 'little')))
        out |= int.from_bytes(raw, 'little') << i
    ds = ','.join(str(d) for d, _ in moves)
    # No 0x prefix. The ordinary fast-literal override leaves this string alone.
    return f'[{ds}] (switchFlags {w} {u} {lanes.bit_length()-1} "{out:x}")'


def rewrite_route(source):
    """Replace just the Net data and the call that checks it."""
    if source.startswith('import LayerRoute\nimport LayerLiteral\n'):
        return source
    w, n, k = (125, 256, 6) if 'namespace Kagome.Certificate.Packed' in source else (192, 256, 8)
    head, rest = source.split('Net : Net := ', 1)
    prefix, base = head.rsplit('noncomputable def ', 1)
    net, theorem = rest.split('theorem ', 1)
    before, after = theorem.split(f'  certify {w} {n} {base}Net ', 1)
    if not before.startswith(base+'Ok : ') or after.count('(by decide +kernel)') != 1:
        raise ValueError(f"Unexpected certificate for {base}")
    moves = layers(net, n, 1 << k)
    setting = flags(w, n << k, moves)
    after = after.replace('(by decide +kernel)', '(by decide +kernel) (by decide +kernel)')
    return ('import LayerRoute\nimport LayerLiteral\n' + prefix + 'theorem ' + before
            + f'  Flat.certify {w} {n} {k} {setting}\n    ' + after)


def prepare_layers(generated, parts):
    """Write 192 key and 192 event overrides into the private build tree."""
    generated, parts = Path(generated), Path(parts)
    names = [f'Row{i}' for i in range(64)]
    names += [f'Col{side}_{i}' for side in range(2) for i in range(64)]
    for family, folder in [('MobileKey', parts), ('MobileGrid', generated)]:
        for name in names:
            file = family + name + '.lean'
            text = rewrite_route((folder/file).read_text())
            dest = parts/file
            if not dest.is_file() or dest.read_text() != text:
                dest.write_text(text)
    print("Prepared 384 mobile permutation checks with packed switch layers.", flush=True)
