"""Produce untrusted Beneš switch settings. Lean checks the resulting permutation.

Run python3 -B route.py 65536 192 256 > Demo.lean then
LEAN_PATH=. lean Demo.lean after compiling Switch.lean and Network.lean.
"""
from collections import defaultdict, deque
from array import array
import random
import sys


def pack(xs, w, n):
    """Pack little-endian lanes into a list of n-lane blocks."""
    if w <= 0 or n <= 0 or len(xs) % n:
        raise ValueError("Require positive w and n, and complete blocks")
    if any(x < 0 or x.bit_length() > w for x in xs):
        raise ValueError("Input exceeds lane")
    if w % 8 == 0:
        def one(block):
            return int.from_bytes(b''.join(x.to_bytes(w//8, 'little') for x in block), 'little')
    else:
        def one(block):
            return sum(x << (i*w) for i, x in enumerate(block))
    return [one(xs[i:i+n]) for i in range(0, len(xs), n)]


def matching(src, dst):
    """Match equal values in order of occurrence, including duplicates."""
    if len(src) != len(dst):
        raise ValueError("List lengths disagree")
    if len(src) >= 131072:
        # Avoid allocating a queue for each distinct large code.
        a = sorted(range(len(src)), key=src.__getitem__)
        b = sorted(range(len(dst)), key=dst.__getitem__)
        p = array("I", [0])*len(a)
        for i,j in zip(a,b):
            if src[i] != dst[j]:
                raise ValueError("Destination is not a permutation of source")
            p[i] = j
        return p
    if len(set(src)) == len(src):
        loc = {x: i for i, x in enumerate(dst)}
        if len(loc) != len(dst):
            raise ValueError("Destination not a permutation of source")
        try:
            return [loc[x] for x in src]
        except KeyError as e:
            raise ValueError("Missing source element") from e
    loc = defaultdict(deque)
    for i, x in enumerate(dst):
        loc[x].append(i)
    try:
        return [loc[x].popleft() for x in src]
    except IndexError as e:
        raise ValueError("Missing source occurrence") from e


def _bits(a):
    bits = bytearray((len(a)+7)//8)
    for i, b in enumerate(a):
        bits[i//8] |= b << (i % 8)
    return int.from_bytes(bits, 'little')


def _split(p):
    h = len(p)//2
    inv = array("I",[0])*len(p)
    for i, j in enumerate(p):
        inv[j] = i
    # Colour the disjoint even cycles of input pairs and output pairs.
    colour = bytearray([2])*len(p)
    for i in range(h):
        while colour[i] == 2:
            colour[i], colour[i ^ h] = 0, 1
            i = inv[p[i ^ h] ^ h]
    low = array("I",(p[i+h*colour[i]] % h for i in range(h)))
    high = array("I",(p[i+h*(1-colour[i])] % h for i in range(h)))
    pre, post = _bits(colour[:h]), _bits([colour[inv[j]] for j in range(h)])
    return pre, post, low, high


def _rows(p):
    if len(p) == 1:
        return []
    if len(p) == 2:
        return [(1,p[0])]
    pre, post, lo, hi = _split(p)
    h = len(lo)
    middle = [(d, a | (b << h)) for (d,a), (_,b) in zip(_rows(lo), _rows(hi))]
    return [(h,pre)] + middle + [(h,post)]


def _route(p, n):
    if len(p) == n:
        ms = ','.join(f'({d},0x{s:x})' for d, s in _rows(p) if s)
        return f'(.leaf [{ms}])'
    pre, post, lo, hi = _split(p)
    return (f'(.split {len(lo)//n} 0x{pre:x} 0x{post:x}\n  '
            f'{_route(lo, n)}\n  {_route(hi,n)})')


def route(src, dst, n):
    if not (len(src) >= n > 0) or (n & (n-1)) or (len(src) & (len(src)-1)):
        raise ValueError("Length and block count must be powers of two")
    return _route(matching(src, dst), n)


def list_lit(blocks):
    return '[' + ',\n  '.join(f'0x{x:x}' for x in blocks) + ']'


def certificate(src, dst, w=192, n=256, name='demo', left=None, right=None):
    """Lean fragment. Import Network and open Kagome.Certificate.Fast first."""
    if w <= 0 or any(x < 0 or x.bit_length() > w for x in src):
        raise ValueError("Input exceeds lane")
    defs = []
    if left is None:
        left = f'{name}Src'
        defs.append(f'def {left} : List Nat := {list_lit(pack(src,w,n))}')
    if right is None:
        right = f'{name}Dst'
        defs.append(f'def {right} : List Nat := {list_lit(pack(dst,w,n))}')
    net = route(src, dst, n)
    defs.append(f'def {name}Net : Net := {net}')
    defs.append(f'theorem {name} : (decodeBlocks {w} {n} ({left})).Perm (decodeBlocks {w} {n} ({right})) :=\n'
                f'  certify {w} {n} {name}Net ({left}) ({right}) (by decide +kernel)')
    return '\n\n'.join(defs)+'\n'


if __name__ == '__main__':
    N, w, n = map(int, sys.argv[1:4])
    rng = random.Random(984671)
    src = [rng.getrandbits(w) for _ in range(N)]
    dst = sorted(src)
    print('import Network\nopen Kagome.Certificate.Fast')
    print('set_option maxRecDepth 100000\nset_option maxHeartbeats 100000000')
    print(certificate(src, dst, w, n))
    print('#print axioms demo')
