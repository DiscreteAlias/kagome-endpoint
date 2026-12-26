"""Independent diagnostic replay of generated routing against packed rows.

This exercises the literal data paths and detects integration errors. The Lean
proofs are the authority on the claims; this Python script contributes no axioms.
"""
import argparse
from pathlib import Path
import re

W = 125
N = 256
KEY = (1 << 104) - 1
OCTET = [sum((((1 << W)-1) << (i*W)) for i in range(8) if c >> i & 1)
         for c in range(256)]
SPLIT = re.compile(r'\.split (\d+) 0x([0-9a-f]+) 0x([0-9a-f]+)|\.leaf \[([^\]]*)\]')
ROW = re.compile(r'\((\d+),0x([0-9a-f]+)\)')
HEX = re.compile(r'0x([0-9a-f]+)')


def masked(bits):
    return int.from_bytes(b''.join(OCTET[c].to_bytes(W, 'little')
                                   for c in bits.to_bytes(N//8, 'little')), 'little')


def exchange(xs, ys, switches):
    if len(xs) != len(ys) or switches.bit_length() > N*len(xs):
        raise ValueError("invalid exchange sizes")
    octets = switches.to_bytes(N*len(xs)//8, 'little')
    width = N//8
    for i, (x, y) in enumerate(zip(xs, ys)):
        mask = masked(int.from_bytes(octets[i*width:(i+1)*width], 'little'))
        delta = (x ^ y) & mask
        xs[i] ^= delta
        ys[i] ^= delta


def replay(steps, blocks):
    h, left, right, moves = next(steps)
    if h is None:
        if len(blocks) != 1:
            raise ValueError("invalid leaf length")
        x = blocks[0]
        for shift, switches in ROW.findall(moves):
            d = int(shift) * W
            mask = masked(int(switches, 16))
            if mask >> (W*N-d) or mask & (mask >> d):
                raise ValueError("invalid internal mask")
            delta = (x ^ (x >> d)) & mask
            x ^= delta ^ (delta << d)
        return [x]
    h = int(h)
    if h * 2 != len(blocks):
        raise ValueError("invalid split")
    lo, hi = blocks[:h], blocks[h:]
    exchange(lo, hi, int(left,16))
    lo, hi = replay(steps, lo), replay(steps, hi)
    exchange(lo, hi, int(right,16))
    return lo + hi


def file_keys(cert, tag):
    cap = tag.capitalize()
    for i in range(1 if tag == "triangle" else 60):
        data = (cert/'Data'/f'{cap}{i:02}.lean').read_text()
        for block in HEX.findall(data):
            x = int(block, 16)
            for _ in range(16):
                yield (x >> 21) & KEY
                x >>= 125
            if x:
                raise ValueError("excess high bits")


def run(root, cert, tag):
    cap = tag.capitalize()
    text = (cert / f'Canonical{cap}Route.lean').read_text()
    src, text = text.split(f'{tag}KeyRouteDst :', 1)
    dst, net = text.split(f'{tag}KeyRouteNet :', 1)
    src = [int(x,16) for x in HEX.findall(src)]
    dst = [int(x,16) for x in HEX.findall(dst)]
    keys = list(file_keys(root/'Kagome'/'Certificate', tag))
    if len(src) * N < len(keys):
        raise ValueError("missing input lanes")
    keys.extend([0] * (len(src)*N-len(keys)))
    for i, x in enumerate(src):
        expected = sum(k << (W*j) for j,k in enumerate(keys[i*N:(i+1)*N]))
        if x != expected:
            raise ValueError(f"mismatched source block {i}")
    print(f"{tag} matches {len(src)} packed input blocks", flush=True)
    del keys
    steps = (m.groups() for m in SPLIT.finditer(net))
    if replay(steps,src) != dst or next(steps, None) is not None:
        raise ValueError("routing mismatch")
    print(f"{tag} permutation replayed", flush=True)
    count = 0
    last = 0
    zeros = False
    for block in dst:
        for _ in range(N):
            key = block & ((1<<W)-1)
            if key == 0:
                zeros = True
            else:
                if zeros or key <= last or key.bit_length() >= W:
                    raise ValueError("expected strict increase followed by zeros")
                last = key
                count += 1
            block >>= W
        if block:
            raise ValueError("extra output lanes")
    if count != {"triangle":10026,"mobile":600000}[tag]:
        raise ValueError("wrong row count")
    print(f"{tag} contains {count} distinct nonzero keys")


if __name__ == '__main__':
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('tag',choices=('triangle','mobile'))
    p.add_argument('--root',type=Path,default=Path.cwd())
    p.add_argument('--cert',type=Path)
    opt = p.parse_args()
    run(opt.root, opt.cert or opt.root/'Kagome'/'Certificate', opt.tag)
