"""Independent finite check of the packed untrusted route proposals.

The tests below model the emitted syntax and do not replace Lean’s kernel.
Run from the network directory after generating triangle sources.
"""
import argparse
from pathlib import Path
import re
from random import Random

HERE = Path(__file__).resolve().parents[2] / 'reflection/generated'


def replay(text, data, n):
    tokens = iter(re.findall(r'\.split|\.leaf|0x[0-9a-f]+|[0-9]+|\]', text))

    def switch(j, d, bits, length, total):
        if bits >> length or bits & (bits >> d):
            raise ValueError("Overlapping switch endpoints")
        if not bits:
            return
        mask = bits.to_bytes((length+7)//8, 'little')
        for k in range(length):
            if mask[k//8] & (1 << (k%8)):
                if k+d >= total:
                    raise ValueError("Out-of-bounds endpoint")
                data[j+k],data[j+k+d] = data[j+k+d],data[j+k]

    def rec(j,m):
        tag = next(tokens)
        if tag == '.leaf':
            assert m == n
            while (d := next(tokens)) != ']':
                switch(j,int(d),int(next(tokens),0),n,n)
        else:
            assert tag == '.split'
            d = int(next(tokens))*n
            assert 2*d == m
            first,last = (int(next(tokens),0) for _ in range(2))
            switch(j,d,first,d,m)
            rec(j,d)
            rec(j+d,d)
            switch(j,d,last,d,m)
    rec(0,len(data))
    assert next(tokens,None) is None


def packed_file(path,prefix):
    text = path.read_text()
    for definition in re.findall(r'def '+prefix+r' : List Nat := \[([^\]]*)\]',text):
        if definition.strip():
            yield from (int(t.strip(),0) for t in definition.split(','))


def unpack(blocks,w,n):
    mask = (1<<w)-1
    for x in blocks:
        for _ in range(n):
            yield x & mask
            x >>= w
        assert x == 0


def literal_blocks(path,prefix,w,n):
    yield from unpack(packed_file(path,prefix),w,n)


def triangle():
    d = list(literal_blocks(HERE/'TriangleDst.lean',r'triangleEventsDstB\d+',192,256))
    s = list(literal_blocks(HERE/'TriangleSrc00Data.lean',r'triangleEventsPart00_\d+Codes',192,256))
    k = int(re.search(r'List.replicate (\d+) 0',(HERE/'TriangleSrcData.lean').read_text())[1])
    s.extend([0]*(256*k))
    assert len(s) == len(d) == 65536 and d[40390:] == [0]*25146
    assert sorted(x for x in s if x) == d[:40390]
    text = (HERE/'TriangleNetwork.lean').read_text().split(' : Net := ',1)[1].split('theorem',1)[0]
    replay(text,s,256)
    assert s==d
    print("Triangle: all 65,536 destinations match, including 25,146 trailing zero lanes")


def mobile(root):
    """Read the actual 64-way Lean transcripts, never the routing functions."""
    rows, width, size, n, w = 64, 256, 4, 256, 192

    def middle(row, name):
        blocks = list(packed_file(root/f'MobileGridData{row}.lean',
                                  f'mobileEventsRow{row}{name}'))
        assert len(blocks) == width
        return blocks

    def route(path):
        return path.read_text().split(' : Net := ',1)[1].split('theorem',1)[0]

    for row in range(rows):
        values = list(unpack(middle(row,'A'),w,n))
        replay(route(root/f'MobileGridRow{row}.lean'),values,n)
        assert values == list(unpack(middle(row,'B'),w,n)), row
    print("Mobile: 64 row transcripts matched", flush=True)

    def side_checks(side, centre):
        xs = []
        if side == 0:
            for i in range(60):
                xs.extend(packed_file(root/f'MobileSrc{i:02}Data.lean',
                                      rf'mobileEventsPart{i:02}_\d+Codes'))
            pad = re.search(r'List.replicate (\d+) 0',(root/'MobileSrcData.lean').read_text())[1]
            xs.extend([0]*int(pad))
        else:
            for i in range(rows):
                xs.extend(packed_file(root/f'MobileDstChunk{i}.lean',r'mobileEventsDstB\d+'))
            prev = 0
            for k,z in enumerate(unpack(xs,w,n)):
                if k < 4_009_738:
                    assert z and z >= prev, k
                else:
                    assert not z, k
                prev = z
        assert len(xs) == rows*width
        ys = [x for row in range(rows) for x in middle(row,centre)]

        def columns(data, j):
            for i in range(rows):
                start = width*i + j*size
                yield from unpack(data[start:start+size],w,n)

        for j in range(width//size):
            values = list(columns(xs,j))
            path = root/f'MobileGridCol{side}_{j}.lean'
            assert f'columns {rows} {width} {j*size} {size}' in path.read_text()
            replay(route(path),values,n)
            assert values == list(columns(ys,j)), (side,j)
        print(f"Mobile: side {side}, 64 column transcripts matched", flush=True)

    side_checks(0,'A')
    side_checks(1,'B')
    print("Mobile: all 4,194,304 destination lanes matched, including 184,566 trailing zeros")


def controls():
    from route import route
    rng = Random(4136)
    for p in range(11):
        for q in range(p+1):
            x = [rng.randrange(11) for _ in range(1<<p)]
            y = x.copy()
            rng.shuffle(y)
            net = route(x,y,1<<q)
            replay(net,x,1<<q)
            assert x==y
    for bad in ('.leaf [(1,0x3)]','.leaf [(2,0x8)]'):
        try:
            replay(bad,list(range(4)),4)
        except ValueError:
            continue
        raise AssertionError("Malformed switch accepted")
    print("66 randomized duplicate-rich routes matched, overlap and out-of-bounds controls detected")


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--mobile',type=Path,help='also check the full default mobile transcript')
    args = parser.parse_args()
    controls()
    triangle()
    if args.mobile:
        mobile(args.mobile)
